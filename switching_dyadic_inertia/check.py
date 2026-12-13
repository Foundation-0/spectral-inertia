"""Replay the certificates, including deliberate failures, in an isolated interpreter."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from exact import det, identity, rejects, require
from orbit import Ball, bracket, generator, verify_orbit
from switching import verify_switching
from tiles import (FULL, SAFE, STEP, X, Y, arrow_test, assemble, children, grids,
                   interior, polynomial_test, verify)


REGIONS = {"safe": (SAFE, 0), "repaired": (FULL, 5)}


def integer(x):
    require(x.denominator == 1, "scale mismatch")
    return x.numerator


class Digest:
    """Word-wise FNV recurrence, for comparison with the C implementation."""

    def __init__(self):
        self.value = 14695981039346656037

    def feed(self, *terms):
        for v in terms:
            self.value = ((self.value ^ integer(v))*1099511628211) % (1 << 64)


def generate():
    return {name: assemble(roots, arrow_test(units*STEP))
            for name, (roots, units) in REGIONS.items()}


def render(covers):
    blocks = []
    for name, leaves in covers.items():
        rows = [', '.join(json.dumps(t, separators=(',', ':')) for t in leaves[i:i+6])
                for i in range(0, len(leaves), 6)]
        blocks.append('  "' + name + '": [\n    ' + ',\n    '.join(rows) + '\n  ]')
    return '{\n' + ',\n'.join(blocks) + '\n}\n'


def load_covers(path):
    def unique(items):
        require(len(dict(items)) == len(items), "repeated field")
        return dict(items)

    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)
    require(type(data) is dict and data.keys() == REGIONS.keys(), "wrong regions")
    for name, (roots, units) in REGIONS.items():
        require(type(data[name]) is list, "leaf list")
        verify(roots, data[name], arrow_test(units*STEP))
    return data


def controls(roots, leaves, test):
    """Accept random valid refinements, then reject matched gaps and duplicates."""
    rng = Random(1729)
    for _ in range(32):
        tiles = leaves.copy()
        # An arbitrary deeper partition can certify the same region.
        for _ in range(rng.randrange(1, 5)):
            group = list(children(tiles.pop(rng.randrange(len(tiles)))))
            tiles.extend(assemble(group, test))
        rng.shuffle(tiles)
        verify(roots, tiles, test)
        i = rng.randrange(len(tiles))
        rejects(verify, roots, tiles[:i]+tiles[i+1:], test)
        # Equal area despite a hole. Find a pair at the same depth.
        i = next(k for k, t in enumerate(tiles)
                 if any(k != l and t[2] == v[2] for l, v in enumerate(tiles)))
        j = next(k for k, v in enumerate(tiles) if k != i and v[2] == tiles[i][2])
        tiles[i] = tiles[j]
        rejects(verify, roots, tiles, test)
    # Trade one tile for four already-covered subtiles elsewhere. Area
    # still agrees and every address is distinct, so ancestry matters.
    i = next(i for i, t in enumerate(leaves[1:], 1) if t[2] == leaves[0][2])
    rejects(verify, roots, leaves[1:] + list(children(leaves[i])), test)
    for bad in ((True, 0, 1), (-1, 0, 1), (0, 0, 16), (0, 2, 1), (0, 0)):
        rejects(verify, roots, [bad]+leaves[1:], test)


def other_controls():
    rejects(verify, SAFE, [(0, 1, 1), (1, 0, 1)], arrow_test(0))
    rejects(verify, FULL, list(FULL), arrow_test(5*STEP))
    rejects(assemble, FULL, arrow_test(0), 6)
    rejects(assemble, FULL, arrow_test(4*STEP), 8)
    rejects(det, ((0.1,),))
    rejects(Ball.inverse, Ball(2, 2))
    rejects(bracket, generator(7), 7, (Ball(0), Ball(1), Ball(2)),
            0, Q(1, 100), Q(1, 1000))
    # A second pencil on a non-square rectangle, with an xy term.
    cross = ((0, 1), (1, 0))
    test = polynomial_test({(0, 0): ((3, 0), (0, 3)), (1, 1): cross,
                            (2, 0): identity(2)}, (-1, 1, 0, 2))
    leaves = assemble(FULL, test)
    require(len(leaves) > 1 and verify(FULL, leaves, test) == 1, "general pencil")
    rejects(polynomial_test, {(0, 0): ((1, 2), (0, 1))})


def check():
    continuous, discrete, sabau = verify_switching()
    pieces, error, lipschitz, period = verify_orbit()
    wrong_sign = interior()
    covers = generate()
    supplied = load_covers(HERE / "covers.json")
    require(supplied == json.loads(render(covers)), "stale cover file")
    digest = Digest()
    for name, (roots, units) in REGIONS.items():
        test = arrow_test(units*STEP)
        controls(roots, covers[name], test)
        for tile in covers[name]:
            centre, bound = test(tile)
            digest.feed(units, *tile, centre*2**32, bound*2**32)
    other_controls()
    count = 0
    for v in grids():
        digest.feed(v)
        count += 1
    require(count == 5376, "grid size")
    shared = {
        "continuous": [integer(continuous[i][i]) for i in range(3)],
        "discrete": [integer(4*discrete[i][i]) for i in range(2)],
        "grid": count, "hash": f"{digest.value:016x}",
        "repaired": len(covers["repaired"]),
        "sabau": [integer(20*sabau[i][j]) for i in range(3) for j in range(i, 3)],
        "safe": len(covers["safe"]),
    }
    extra = {
        "centre_error_upper_e-26": -((-error*10**26)//1),
        "derivative_upper_e-9": -((-lipschitz*10**9)//1),
        "period": [str(period.c-period.r), str(period.c+period.r)],
        "time_slices": pieces, "near_boundary_det": str(wrong_sign),
        "interior": [str(X), str(Y)],
    }
    return shared, extra


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--emit", action="store_true", help="write the covers to stdout")
    options.add_argument("--verify", type=Path, help="check another pair of covers")
    options.add_argument("--details", action="store_true", help="include the interval bounds")
    args = parser.parse_args()
    if args.emit:
        sys.stdout.write(render(generate()))
    elif args.verify:
        load_covers(args.verify)
        print('{"valid":true}')
    else:
        summary, extra = check()
        if args.details:
            summary.update(extra)
        print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
