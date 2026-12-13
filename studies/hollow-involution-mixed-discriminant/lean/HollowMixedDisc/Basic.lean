prelude
import Init.Data.Int.Basic
import Init.NotationExtra
import Init.RCases
set_option Elab.async false

/-!
# Hollow involutions and mixed discriminants

All scalar identities are polynomial. Rational data are recorded with
denominators cleared, including the spectral and capacity comparisons.
-/
namespace HollowMixedDisc

structure Ops (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
structure RingOps (α : Type) extends Ops α where
  ac : ∀ a b, add a b = add b a
  aa : ∀ a b c, add (add a b) c = add a (add b c)
  az : ∀ a, add a zero = a
  an : ∀ a, add a (neg a) = zero
  ma : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mo : ∀ a, mul a one = a
  om : ∀ a, mul one a = a
  md : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  dm : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

structure CommRing (α : Type) extends RingOps α where
  mc : ∀ a b, mul a b = mul b a

structure BlockRing (α : Type) extends RingOps α where
  tr : α → α
  tt : ∀ a, tr (tr a) = a
  ta : ∀ a b, tr (add a b) = add (tr a) (tr b)
  tn : ∀ a, tr (neg a) = neg (tr a)
  tm : ∀ a b, tr (mul a b) = mul (tr b) (tr a)
  to_id : tr one = one

namespace Ops
variable {α : Type} (R : Ops α)

def sub (x y : α) := R.add x (R.neg y)
def two := R.add R.one R.one
def sq (x : α) := R.mul x x

end Ops
namespace RingOps
variable {α : Type} (R : RingOps α)
theorem za (x : α) : R.add R.zero x = x := (R.ac ..).trans (R.az x)
theorem na (x : α) : R.add (R.neg x) x = R.zero := (R.ac ..).trans (R.an x)
theorem swap (x y z : α) : R.add x (R.add y z) = R.add y (R.add x z) := by
  rw [← R.aa, R.ac x, R.aa]

theorem inverse {x y : α} (h : R.add x y = R.zero) : x = R.neg y := by
  rw [← R.az x, ← R.an y, ← R.aa, h, R.za]

theorem nn (x : α) : R.neg (R.neg x) = x := (R.inverse (R.an x)).symm
theorem nz : R.neg R.zero = R.zero := (R.inverse (R.az _)).symm

theorem negSum (x y : α) : R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  symm
  apply R.inverse
  rw [R.aa, R.swap (R.neg y), R.na, R.az, R.na]

theorem mz (x : α) : R.mul x R.zero = R.zero := by
  have h := R.md x R.zero R.zero
  rw [R.az] at h
  have p := congrArg (fun t => R.add t (R.neg (R.mul x R.zero))) h
  rw [R.aa, R.an, R.az] at p
  exact p.symm

theorem zm (x : α) : R.mul R.zero x = R.zero := by
  have h := R.dm R.zero R.zero x
  rw [R.az] at h
  have p := congrArg (fun t => R.add t (R.neg (R.mul R.zero x))) h
  rw [R.aa, R.an, R.az] at p
  exact p.symm

theorem mn (x y : α) : R.mul x (R.neg y) = R.neg (R.mul x y) := by
  apply R.inverse
  rw [← R.md, R.na, R.mz]

theorem nm (x y : α) : R.mul (R.neg x) y = R.neg (R.mul x y) := by
  apply R.inverse
  rw [← R.dm, R.na, R.zm]
end RingOps

/-! ## Integer arithmetic via pairs of natural numbers -/
namespace Difference
open Int
abbrev D := Int.subNatNat

theorem drop (m n : Nat) : D (m+1) (n+1) = D m n := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem pos (m : Nat) : D m 0 = ofNat m := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem neg (n : Nat) : D 0 (n+1) = negSucc n := rfl

theorem repr (x : Int) : ∃ m n, x = D m n := by
  cases x with
  | ofNat n => exact ⟨n, 0, (pos _).symm⟩
  | negSucc n => exact ⟨0, n+1, rfl⟩

theorem cancel (m n k : Nat) : D (m+k) (n+k) = D m n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (drop ..).trans ih

theorem add (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b => rw [drop, Nat.succ_add, Nat.succ_add, drop, ih]
    | zero =>
      rw [pos, Nat.zero_add]
      clear ih
      induction c generalizing d with
      | succ c ic =>
        cases d with
        | succ d => rw [drop, Nat.add_succ (a+1) c, drop, ic]
        | zero => rw [pos, pos]; rfl
      | zero =>
        cases d with
        | zero => rw [pos, pos]; rfl
        | succ d => rfl
  | zero =>
    rw [Nat.zero_add]
    induction c generalizing d with
    | succ c ic =>
      cases d with
      | succ d => rw [drop, Nat.add_succ b d, drop, ic]
      | zero =>
        rw [pos]
        cases b with
        | zero => rw [pos, pos]; exact congrArg ofNat (Nat.zero_add _)
        | succ b => rfl
    | zero =>
      cases b with
      | zero =>
        rw [Nat.zero_add, pos]
        cases d <;> rfl
      | succ b =>
        cases d with
        | zero => rfl
        | succ d => rw [Nat.succ_add]; rfl

theorem flip (a b : Nat) : -D a b = D b a := by
  induction a generalizing b with
  | zero => cases b <;> rw [pos] <;> rfl
  | succ a ih =>
    cases b with
    | zero => rw [pos]; rfl
    | succ b => rw [drop, drop, ih]

theorem rd (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem mul (a b c d : Nat) : D a b * D c d = D (a*c+b*d) (a*d+b*c) := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b =>
      rw [drop, ih, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul,
        Nat.add_assoc, Nat.add_left_comm c, ← Nat.add_assoc,
        Nat.add_assoc (a*d), Nat.add_left_comm d, ← Nat.add_assoc (a*d),
        Nat.add_comm d c, cancel]
    | zero =>
      clear ih
      rw [pos, Nat.zero_mul, Nat.zero_mul]
      change ofNat (a+1) * D c d = D ((a+1)*c) ((a+1)*d)
      induction c generalizing d with
      | succ c ic =>
        cases d with
        | succ d => rw [drop, Nat.mul_succ, Nat.mul_succ, cancel, ic]
        | zero => rw [pos, Nat.mul_zero, pos]; rfl
      | zero =>
        rw [Nat.mul_zero]
        cases d with
        | zero => rfl
        | succ d => change negOfNat ((a+1)*(d+1)) = D 0 ((a+1)*(d+1)); cases (a+1)*(d+1) <;> rfl
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    induction c generalizing d with
    | succ c ic =>
      cases d with
      | succ d => rw [drop, Nat.mul_succ, Nat.mul_succ, cancel, ic]
      | zero =>
        rw [pos, Nat.mul_zero]
        cases b with
        | zero => rw [Nat.zero_mul]; exact congrArg ofNat (Nat.zero_mul (c+1))
        | succ b => change negOfNat ((b+1)*(c+1)) = D 0 ((b+1)*(c+1)); cases (b+1)*(c+1) <;> rfl
    | zero =>
      rw [Nat.mul_zero, pos]
      cases b with
      | zero =>
        cases d with
        | zero => rfl
        | succ d => rw [Nat.zero_mul]; exact congrArg negOfNat (Nat.zero_mul (d+1))
      | succ b => cases d <;> rfl

theorem mulComm (x y : Int) : x*y = y*x := by
  obtain ⟨a,b,rfl⟩ := repr x
  obtain ⟨c,d,rfl⟩ := repr y
  rw [mul, mul, Nat.mul_comm c, Nat.mul_comm d b, Nat.mul_comm c, Nat.mul_comm d,
    Nat.add_comm (b*c)]

theorem distrib (x y z : Int) : x*(y+z) = x*y+x*z := by
  obtain ⟨a,b,rfl⟩ := repr x
  obtain ⟨c,d,rfl⟩ := repr y
  obtain ⟨e,f,rfl⟩ := repr z
  rw [add, mul, mul, mul, add]
  simp only [-eq_self, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]; rfl
end Difference

open Difference in
def intRing : CommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  ac x y := by
    obtain ⟨a,b,rfl⟩ := repr x
    obtain ⟨c,d,rfl⟩ := repr y
    rw [Difference.add, Difference.add, Nat.add_comm a, Nat.add_comm b]
  aa x y z := by
    obtain ⟨a,b,rfl⟩ := repr x
    obtain ⟨c,d,rfl⟩ := repr y
    obtain ⟨e,f,rfl⟩ := repr z
    simp only [-eq_self, Difference.add, Nat.add_assoc]; rfl
  az x := by cases x <;> rfl
  an x := by
    obtain ⟨a,b,rfl⟩ := repr x
    rw [Difference.flip, Difference.add, Nat.add_comm b, ← Nat.zero_add (a+b), cancel]
    rfl
  ma x y z := by
    obtain ⟨a,b,rfl⟩ := repr x
    obtain ⟨c,d,rfl⟩ := repr y
    obtain ⟨e,f,rfl⟩ := repr z
    simp only [-eq_self, Difference.mul, rd, Nat.mul_add, assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]; rfl
  mo x := by
    obtain ⟨a,b,rfl⟩ := repr x
    change D a b * D 1 0 = _
    rw [Difference.mul, Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add]
  om x := by
    rw [mulComm]
    obtain ⟨a,b,rfl⟩ := repr x
    change D a b * D 1 0 = _
    rw [Difference.mul, Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add]
  md := distrib
  dm x y z := by rw [mulComm, distrib, mulComm z, mulComm z]
  mc := mulComm

/-! ## Polynomial calculations

First lift negative terms into a single difference. Cross addition then
reduces equality to associativity and commutativity of sums and products.
-/
namespace CommRing
variable {α : Type} (R : CommRing α)

theorem mswap (a b c : α) : R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.ma, R.mc a, R.ma]

end CommRing

/-! A small polynomial checker. Products are sorted by variable index.
Positive and negative monomials are accumulated separately. The sorting
key only affects completeness, since equality checks the actual lists. -/
namespace Polynomial

inductive E where
  | zero | one | v (i : Nat) | add (a b : E) | neg (a : E) | mul (a b : E)

open E
def ops : Ops E := ⟨zero,one,add,neg,mul⟩
instance : Add E := ⟨add⟩
instance : Sub E := ⟨ops.sub⟩
instance : Mul E := ⟨mul⟩
instance : Neg E := ⟨neg⟩
instance : OfNat E 0 := ⟨zero⟩
instance : OfNat E 1 := ⟨one⟩

abbrev M := List Nat
abbrev P := List M

def ins (i : Nat) : M → M
  | [] => [i]
  | j :: m => if Nat.ble i j then i :: j :: m else j :: ins i m

def prod (n : M) : M → M
  | [] => n
  | i :: m => ins i (prod n m)

def cat (b : P) : P → P
  | [] => b
  | m :: a => m :: cat b a

def scale (m : M) : P → P
  | [] => []
  | n :: b => prod n m :: scale m b

def times (b : P) : P → P
  | [] => []
  | m :: a => cat (times b a) (scale m b)

def plus (a b : P × P) : P × P := (cat b.1 a.1, cat b.2 a.2)
def mult (a b : P × P) : P × P :=
  (cat (times b.2 a.2) (times b.1 a.1), cat (times b.1 a.2) (times b.2 a.1))

def norm : E → P × P
  | zero => ([],[])
  | one => ([[]],[])
  | v i => ([[i]],[])
  | add a b => plus (norm a) (norm b)
  | neg a => ((norm a).2, (norm a).1)
  | mul a b => mult (norm a) (norm b)

def key : M → Nat
  | [] => 0
  | i :: m => i + 1 + 64 * key m

def put (m : M) : P → P
  | [] => [m]
  | n :: b => if Nat.ble (key m) (key n) then m :: n :: b else n :: put m b

def sort : P → P
  | [] => []
  | m :: a => put m (sort a)

def side (x y : E) := sort (cat (norm y).2 (norm x).1)

variable {α : Type} (R : CommRing α) (ρ : List α)

def lookup : List α → Nat → α
  | [], _ => R.zero
  | x :: _, 0 => x
  | _ :: xs, i+1 => lookup xs i

def eval : E → α
  | zero => R.zero
  | one => R.one
  | v i => lookup R ρ i
  | add a b => R.add (eval a) (eval b)
  | neg a => R.neg (eval a)
  | mul a b => R.mul (eval a) (eval b)

def mon : M → α
  | [] => R.one
  | i :: m => R.mul (lookup R ρ i) (mon m)
def val : P → α
  | [] => R.zero
  | m :: a => R.add (mon R ρ m) (val a)

theorem insertVar (i : Nat) (m : M) :
    mon R ρ (ins i m) = R.mul (lookup R ρ i) (mon R ρ m) := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    rw [ins]
    cases Nat.ble i j with
    | true => rfl
    | false => exact (congrArg (R.mul (lookup R ρ j)) ih).trans (R.mswap ..)

theorem product (m n : M) : mon R ρ (prod n m) = R.mul (mon R ρ m) (mon R ρ n) := by
  induction m with
  | nil => exact (R.om _).symm
  | cons i m ih => rw [prod, insertVar, ih, mon.eq_2, R.ma]

theorem append (a b : P) : val R ρ (cat b a) = R.add (val R ρ a) (val R ρ b) := by
  induction a with
  | nil => exact (R.za _).symm
  | cons m a ih => rw [cat, val, ih, val.eq_2, R.aa]

theorem scaling (m : M) (b : P) : val R ρ (scale m b) = R.mul (mon R ρ m) (val R ρ b) := by
  induction b with
  | nil => exact (R.mz _).symm
  | cons n b ih => rw [scale, val, product, ih, val.eq_2, R.md]

theorem multiply (a b : P) : val R ρ (times b a) = R.mul (val R ρ a) (val R ρ b) := by
  induction a with
  | nil => exact (R.zm _).symm
  | cons m a ih => rw [times, append, scaling, ih, val.eq_2, R.dm]

theorem insertMon (m : M) (a : P) : val R ρ (put m a) = R.add (mon R ρ m) (val R ρ a) := by
  induction a with
  | nil => rfl
  | cons n a ih =>
    rw [put]
    cases Nat.ble (key m) (key n) with
    | true => rfl
    | false => exact (congrArg (R.add (mon R ρ n)) ih).trans (R.swap ..)

theorem sorted (a : P) : val R ρ (sort a) = val R ρ a := by
  induction a with
  | nil => rfl
  | cons m a ih => rw [sort, insertMon, ih]; rfl

theorem sound (x : E) : eval R ρ x = R.sub (val R ρ (norm x).1) (val R ρ (norm x).2) := by
  induction x with
  | zero => exact ((R.za _).trans R.nz).symm
  | one => exact ((congrArg (R.add (R.add R.one R.zero)) R.nz).trans
      ((R.az _).trans (R.az _))).symm
  | v i =>
    change lookup R ρ i = R.sub (R.add (R.mul (lookup R ρ i) R.one) R.zero) R.zero
    rw [Ops.sub, R.mo, R.nz, R.az, R.az]
  | neg x ih =>
    rw [eval, ih, norm, Ops.sub, R.negSum, R.nn, R.ac]; rfl
  | add x y hx hy =>
    rw [eval, hx, hy, norm]
    dsimp only [plus, Ops.sub]
    rw [append, append, R.negSum, R.aa, R.aa, R.swap (R.neg _)]
  | mul x y hx hy =>
    rw [eval, hx, hy, norm]
    dsimp only [mult, Ops.sub]
    rw [append, append, multiply, multiply, multiply, multiply, R.negSum,
      R.dm, R.md, R.md, R.mn, R.nm, R.nm, R.mn, R.nn]
    simp only [-eq_self, R.aa, R.ac]
    rfl

theorem check (x y : E) (h : side x y = side y x) : eval R ρ x = eval R ρ y := by
  have e := congrArg (val R ρ) h
  unfold side at e
  rw [sorted, sorted, append, append] at e
  rw [sound, sound, Ops.sub, Ops.sub]
  have f := congrArg (fun t => R.add t (R.neg (val R ρ (norm y).2))) e
  rw [R.aa, R.an, R.az] at f
  rw [f, R.aa, R.aa, R.swap _ (R.neg _), R.an, R.az]
end Polynomial

/-! ## Family A. Complementary blocks in any ring with transpose -/
namespace BlockRing
variable {α : Type} (R : BlockRing α)

def Tight (u v : α) := R.add (R.mul (R.tr u) u) (R.mul (R.tr v) v) = R.one
def cross (u v : α) := R.mul R.two (R.mul u (R.tr v))
def corner (u : α) := R.sub (R.cross u u) R.one

theorem reverse {u v : α} (h : R.Tight u v) : R.Tight v u := (R.ac ..).trans h

theorem cross_transpose (u v : α) : R.tr (R.cross u v) = R.cross v u := by
  unfold cross Ops.two
  rw [R.dm, R.dm, R.om, R.om, R.ta, R.tm, R.tt]

theorem symmetric (u : α) : R.tr (R.corner u) = R.corner u := by
  unfold corner Ops.sub
  rw [R.ta, R.tn, R.to_id, R.cross_transpose]

-- Factor the two middle Gram matrices before applying tightness.
theorem projector {u v : α} (h : R.Tight u v) (x y : α) :
    R.add (R.mul (R.cross x u) (R.cross u y)) (R.mul (R.cross x v) (R.cross v y)) =
    R.add (R.cross x y) (R.cross x y) := by
  have e : R.add (R.mul (R.cross x u) (R.mul u (R.tr y))) (R.mul (R.cross x v) (R.mul v (R.tr y))) = R.cross x y := by
    unfold cross
    rw [R.ma, R.ma x, ← R.ma (R.tr u), R.ma R.two (R.mul x (R.tr v)), R.ma x (R.tr v),
      ← R.ma (R.tr v), ← R.md, ← R.md, ← R.dm, h, R.om]
  have d (z : α) : R.cross z y = R.add (R.mul z (R.tr y)) (R.mul z (R.tr y)) := by
    unfold cross Ops.two
    rw [R.dm, R.om]
  rw [d u, d v, R.md, R.md, R.aa, R.swap (R.mul (R.cross x u) _) (R.mul (R.cross x v) _), ← R.aa, e]

theorem diagonal {u v : α} (h : R.Tight u v) :
    R.add (R.mul (R.corner u) (R.corner u)) (R.mul (R.cross u v) (R.cross v u)) = R.one := by
  have step (a b : α) (e : R.add (R.mul a a) b = R.add a a) :
      R.add (R.mul (R.sub a R.one) (R.sub a R.one)) b = R.one := by
    unfold Ops.sub
    rw [R.dm, R.md, R.mn, R.mo, R.nm, R.om, R.negSum, R.nn,
      R.aa, R.aa, R.aa, R.ac R.one b, R.swap (R.neg a) b, R.swap (R.neg a) b,
      ← R.aa, e, R.aa, ← R.aa a (R.neg a), R.an, R.za, ← R.aa, R.an, R.za]
  exact step _ _ (R.projector h u u)

theorem offDiagonal {u v : α} (h : R.Tight u v) :
    R.add (R.mul (R.corner u) (R.cross u v)) (R.mul (R.cross u v) (R.corner v)) = R.zero := by
  unfold corner Ops.sub
  rw [R.dm, R.md, R.nm, R.mn, R.om, R.mo, R.aa, R.swap (R.neg _), ← R.aa,
    R.projector h, ← R.negSum, R.an]

theorem offDiagonal' {u v : α} (h : R.Tight u v) :
    R.add (R.mul (R.cross v u) (R.corner u)) (R.mul (R.corner v) (R.cross v u)) = R.zero :=
  (R.ac ..).trans (R.offDiagonal (R.reverse h))

theorem involution {u v : α} (h : R.Tight u v) :
    (R.add (R.mul (R.corner u) (R.corner u)) (R.mul (R.cross u v) (R.cross v u)) = R.one) ∧
    (R.add (R.mul (R.corner v) (R.corner v)) (R.mul (R.cross v u) (R.cross u v)) = R.one) ∧
    (R.add (R.mul (R.corner u) (R.cross u v)) (R.mul (R.cross u v) (R.corner v)) = R.zero) ∧
    (R.add (R.mul (R.cross v u) (R.corner u)) (R.mul (R.corner v) (R.cross v u)) = R.zero) :=
  ⟨R.diagonal h, R.diagonal (R.reverse h), R.offDiagonal h, R.offDiagonal' h⟩

theorem intertwine {u v : α} (h : R.Tight u v) :
    R.mul (R.corner u) (R.cross u v) = R.neg (R.mul (R.cross u v) (R.corner v)) :=
  R.inverse (R.offDiagonal h)

theorem intertwine' {u v : α} (h : R.Tight u v) :
    R.mul (R.cross v u) (R.corner u) = R.neg (R.mul (R.corner v) (R.cross v u)) :=
  R.inverse (R.offDiagonal' h)

def pow (a : α) : Nat → α
  | 0 => R.one
  | k+1 => R.mul (pow a k) a
def sign : Nat → α
  | 0 => R.one
  | k+1 => R.neg (sign k)

theorem powers {u v : α} (h : R.Tight u v) (k : Nat) :
    R.mul (R.pow (R.corner u) k) (R.cross u v) =
      R.mul (R.sign k) (R.mul (R.cross u v) (R.pow (R.corner v) k)) := by
  induction k with
  | zero => rw [pow, pow, sign, R.mo]
  | succ k ih =>
    rw [pow, pow, sign, R.ma, R.intertwine h, R.mn, ← R.ma, ih, R.nm, R.ma, R.ma]

theorem eigen_reflection {u v w l : α} (h : R.Tight u v)
    (ev : R.mul (R.corner v) w = R.mul w l) :
    R.mul (R.corner u) (R.mul (R.cross u v) w) = R.mul (R.mul (R.cross u v) w) (R.neg l) := by
  rw [← R.ma, R.intertwine h, R.nm, R.ma, ev, ← R.ma, R.mn]
end BlockRing

/-! ## Small matrices and determinants -/
instance {α : Type} : Coe (CommRing α) (Ops α) := ⟨fun R => R.toOps⟩


structure Mat2 (α : Type) where
  a : α
  b : α
  c : α
  d : α

namespace Mat2
variable {α : Type} (R : Ops α)
def add (X Y : Mat2 α) : Mat2 α :=
  ⟨R.add X.a Y.a, R.add X.b Y.b,
   R.add X.c Y.c, R.add X.d Y.d⟩
def neg (X : Mat2 α) : Mat2 α :=
  ⟨R.neg X.a, R.neg X.b,
   R.neg X.c, R.neg X.d⟩
def sub (X Y : Mat2 α) := add R X (neg R Y)
def smul (s : α) (X : Mat2 α) : Mat2 α :=
  ⟨R.mul s X.a, R.mul s X.b,
   R.mul s X.c, R.mul s X.d⟩
def mul (X Y : Mat2 α) : Mat2 α :=
  ⟨R.add (R.mul X.a Y.a) (R.mul X.b Y.c), R.add (R.mul X.a Y.b) (R.mul X.b Y.d),
   R.add (R.mul X.c Y.a) (R.mul X.d Y.c), R.add (R.mul X.c Y.b) (R.mul X.d Y.d)⟩
def transpose (X : Mat2 α) : Mat2 α :=
  ⟨X.a, X.c,
   X.b, X.d⟩
def diag (a b : α) : Mat2 α :=
  ⟨a, R.zero,
   R.zero, b⟩
def identity := diag R R.one R.one
def trace (X : Mat2 α) := R.add X.a X.d
def pinch (X : Mat2 α) := diag R X.a X.d
def commutator (X Y : Mat2 α) := sub R (mul R X Y) (mul R Y X)
def frobSq (X : Mat2 α) := trace R (mul R (transpose X) X)
def gram (U : Mat2 α) := mul R U (transpose U)
def corner (U : Mat2 α) := sub R (smul R R.two (gram R U)) (identity R)
def Tight (U V : Mat2 α) :=
  add R (mul R (transpose U) U) (mul R (transpose V) V) = identity R

theorem ext {X Y : Mat2 α}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; cases ha; cases hb; cases hc; cases hd; rfl

def vars (k : Nat) : Mat2 Polynomial.E :=
  ⟨Polynomial.E.v (k+0), Polynomial.E.v (k+1), Polynomial.E.v (k+2), Polynomial.E.v (k+3)⟩
end Mat2


structure Mat3 (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α
  g : α
  h : α
  i : α

namespace Mat3
variable {α : Type} (R : Ops α)
def add (X Y : Mat3 α) : Mat3 α :=
  ⟨R.add X.a Y.a, R.add X.b Y.b, R.add X.c Y.c,
   R.add X.d Y.d, R.add X.e Y.e, R.add X.f Y.f,
   R.add X.g Y.g, R.add X.h Y.h, R.add X.i Y.i⟩
def neg (X : Mat3 α) : Mat3 α :=
  ⟨R.neg X.a, R.neg X.b, R.neg X.c,
   R.neg X.d, R.neg X.e, R.neg X.f,
   R.neg X.g, R.neg X.h, R.neg X.i⟩
def sub (X Y : Mat3 α) := add R X (neg R Y)
def smul (s : α) (X : Mat3 α) : Mat3 α :=
  ⟨R.mul s X.a, R.mul s X.b, R.mul s X.c,
   R.mul s X.d, R.mul s X.e, R.mul s X.f,
   R.mul s X.g, R.mul s X.h, R.mul s X.i⟩
def mul (X Y : Mat3 α) : Mat3 α :=
  ⟨R.add (R.add (R.mul X.a Y.a) (R.mul X.b Y.d)) (R.mul X.c Y.g), R.add (R.add (R.mul X.a Y.b) (R.mul X.b Y.e)) (R.mul X.c Y.h), R.add (R.add (R.mul X.a Y.c) (R.mul X.b Y.f)) (R.mul X.c Y.i),
   R.add (R.add (R.mul X.d Y.a) (R.mul X.e Y.d)) (R.mul X.f Y.g), R.add (R.add (R.mul X.d Y.b) (R.mul X.e Y.e)) (R.mul X.f Y.h), R.add (R.add (R.mul X.d Y.c) (R.mul X.e Y.f)) (R.mul X.f Y.i),
   R.add (R.add (R.mul X.g Y.a) (R.mul X.h Y.d)) (R.mul X.i Y.g), R.add (R.add (R.mul X.g Y.b) (R.mul X.h Y.e)) (R.mul X.i Y.h), R.add (R.add (R.mul X.g Y.c) (R.mul X.h Y.f)) (R.mul X.i Y.i)⟩
def transpose (X : Mat3 α) : Mat3 α :=
  ⟨X.a, X.d, X.g,
   X.b, X.e, X.h,
   X.c, X.f, X.i⟩
def diag (a b c : α) : Mat3 α :=
  ⟨a, R.zero, R.zero,
   R.zero, b, R.zero,
   R.zero, R.zero, c⟩
def identity := diag R R.one R.one R.one
def trace (X : Mat3 α) := R.add (R.add X.a X.e) X.i
def pinch (X : Mat3 α) := diag R X.a X.e X.i
def commutator (X Y : Mat3 α) := sub R (mul R X Y) (mul R Y X)
def frobSq (X : Mat3 α) := trace R (mul R (transpose X) X)
def gram (U : Mat3 α) := mul R U (transpose U)
def corner (U : Mat3 α) := sub R (smul R R.two (gram R U)) (identity R)
def Tight (U V : Mat3 α) :=
  add R (mul R (transpose U) U) (mul R (transpose V) V) = identity R

theorem ext {X Y : Mat3 α}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) (he : X.e = Y.e) (hf : X.f = Y.f) (hg : X.g = Y.g) (hh : X.h = Y.h) (hi : X.i = Y.i) : X = Y := by
  cases X; cases Y; cases ha; cases hb; cases hc; cases hd; cases he; cases hf; cases hg; cases hh; cases hi; rfl

def vars (k : Nat) : Mat3 Polynomial.E :=
  ⟨Polynomial.E.v (k+0), Polynomial.E.v (k+1), Polynomial.E.v (k+2), Polynomial.E.v (k+3), Polynomial.E.v (k+4), Polynomial.E.v (k+5), Polynomial.E.v (k+6), Polynomial.E.v (k+7), Polynomial.E.v (k+8)⟩
end Mat3

open Polynomial (E ops check)
open Polynomial.E (v)

section Scalar
variable {α : Type} (R : CommRing α)

def three := R.add R.two R.one
def six := R.add (three R) (three R)

theorem pentagram_factor (x a : α) :
    R.sub (R.sub (R.mul (R.mul x x) x) (R.mul (three R) x)) (R.sub (R.mul (three R) a) (R.mul (R.mul a a) a)) =
    R.mul (R.add x a) (R.sub (R.add (R.sub (R.mul x x) (R.mul a x)) (R.mul a a)) (three R)) := by
  exact check R [x,a,three R]
    (v 0*v 0*v 0-v 2*v 0-(v 2*v 1-v 1*v 1*v 1))
    ((v 0+v 1)*(v 0*v 0-v 1*v 0+v 1*v 1-v 2)) (by decide +kernel)
end Scalar


/-! ## Quadratic extensions and the quartic tower

In the basis (1,u) reduce u² to p + q u. Iterating this construction
with u = α² and then adjoining its square root gives the quartic basis.
-/
structure Ext (α : Type) (p q : α) where
  a : α
  b : α
  deriving DecidableEq

namespace Ext
variable {α : Type} (R : Ops α) (p q : α)

def plus (x y : Ext α p q) : Ext α p q := ⟨R.add x.a y.a, R.add x.b y.b⟩
def minus (x : Ext α p q) : Ext α p q := ⟨R.neg x.a, R.neg x.b⟩
def times (x y : Ext α p q) : Ext α p q :=
  ⟨R.add (R.mul x.a y.a) (R.mul (R.mul p x.b) y.b),
   R.add (R.add (R.mul x.a y.b) (R.mul x.b y.a)) (R.mul (R.mul q x.b) y.b)⟩

theorem ext {p q : α} {x y : Ext α p q} (h : x.a = y.a) (k : x.b = y.b) : x = y := by
  cases x; cases y; cases h; cases k; rfl

def pair (i : Nat) : Ext E (v 0) (v 1) := ⟨v i,v (i+1)⟩

set_option maxHeartbeats 800000 in
def ring (R : CommRing α) (p q : α) : CommRing (Ext α p q) where
  zero := ⟨R.zero, R.zero⟩
  one := ⟨R.one, R.zero⟩
  add := plus R.toOps p q
  neg := minus R.toOps p q
  mul := times R.toOps p q
  ac x y := ext (R.ac ..) (R.ac ..)
  aa x y z := ext (R.aa ..) (R.aa ..)
  az x := ext (R.az _) (R.az _)
  an x := ext (R.an _) (R.an _)
  ma x y z := by
    let m := times ops (v 0) (v 1)
    let u := m (m (pair 2) (pair 4)) (pair 6)
    let w := m (pair 2) (m (pair 4) (pair 6))
    let ρ := [p,q,x.a,x.b,y.a,y.b,z.a,z.b]
    exact ext (check R ρ u.a w.a (by decide +kernel)) (check R ρ u.b w.b (by decide +kernel))
  mo x := by
    apply ext <;> dsimp only [times] <;> simp only [-eq_self, R.mo, R.mz, R.az, R.za] <;> rfl
  om x := by
    apply ext <;> dsimp only [times] <;> simp only [-eq_self, R.om, R.mz, R.zm, R.az] <;> rfl
  md x y z := by
    let m := times ops (v 0) (v 1)
    let a := plus ops (v 0) (v 1)
    let u := m (pair 2) (a (pair 4) (pair 6))
    let w := a (m (pair 2) (pair 4)) (m (pair 2) (pair 6))
    let ρ := [p,q,x.a,x.b,y.a,y.b,z.a,z.b]
    exact ext (check R ρ u.a w.a (by decide +kernel)) (check R ρ u.b w.b (by decide +kernel))
  dm x y z := by
    let m := times ops (v 0) (v 1)
    let a := plus ops (v 0) (v 1)
    let u := m (a (pair 2) (pair 4)) (pair 6)
    let w := a (m (pair 2) (pair 6)) (m (pair 4) (pair 6))
    let ρ := [p,q,x.a,x.b,y.a,y.b,z.a,z.b]
    exact ext (check R ρ u.a w.a (by decide +kernel)) (check R ρ u.b w.b (by decide +kernel))
  mc x y := by
    let m := times ops (v 0) (v 1)
    let u := m (pair 2) (pair 4)
    let w := m (pair 4) (pair 2)
    let ρ := [p,q,x.a,x.b,y.a,y.b]
    exact ext (check R ρ u.a w.a (by decide +kernel)) (check R ρ u.b w.b (by decide +kernel))
end Ext

abbrev ZSqrt3 := Ext Int 3 0
abbrev ZSqrt5 := Ext Int 5 0
def sqrt3Ring := Ext.ring intRing 3 0
def sqrt5Ring := Ext.ring intRing 5 0
abbrev ZBeta := Ext Int (-5) 5
def betaRing := Ext.ring intRing (-5) 5
abbrev ZAlpha := Ext ZBeta ⟨0,1⟩ ⟨0,0⟩
def alphaRing := Ext.ring betaRing ⟨0,1⟩ ⟨0,0⟩

namespace ZAlpha
def coeff (c0 c1 c2 c3 : Int) : ZAlpha := ⟨⟨c0,c2⟩,⟨c1,c3⟩⟩
def z (i : Int) := coeff i 0 0 0
def alpha := coeff 0 1 0 0
def root5 := alphaRing.sub (z 5) (alphaRing.mul (z 2) (alphaRing.sq alpha))
def twiceC := alphaRing.sub (z 2) (alphaRing.sq alpha)
def twiceR := alphaRing.sub (alphaRing.mul (z 3) alpha) (alphaRing.mul (alphaRing.sq alpha) alpha)

theorem quartic : alphaRing.add (alphaRing.sub (alphaRing.sq (alphaRing.sq alpha)) (alphaRing.mul (z 5) (alphaRing.sq alpha))) (z 5) = z 0 := rfl
theorem sqrt5_sq : alphaRing.sq root5 = z 5 := rfl
theorem circle : alphaRing.add (alphaRing.sq twiceC) (alphaRing.sq twiceR) = z 4 := rfl
theorem attainment (x : ZAlpha) :
    alphaRing.sub (alphaRing.sub (alphaRing.mul (alphaRing.mul x x) x) (alphaRing.mul (z 3) x)) twiceR =
    alphaRing.mul (alphaRing.add x alpha) (alphaRing.sub (alphaRing.add (alphaRing.sub (alphaRing.sq x) (alphaRing.mul alpha x)) (alphaRing.sq alpha)) (z 3)) :=
  pentagram_factor alphaRing x alpha
end ZAlpha



section Determinants
variable {α : Type} (R : Ops α)

def det2 (X : Mat2 α) := R.sub (R.mul X.a X.d) (R.mul X.b X.c)
structure Vec (α : Type) where
  x : α
  y : α
  z : α

def row1 (X : Mat3 α) : Vec α := ⟨X.a,X.b,X.c⟩
def row2 (X : Mat3 α) : Vec α := ⟨X.d,X.e,X.f⟩
def row3 (X : Mat3 α) : Vec α := ⟨X.g,X.h,X.i⟩
def dot (u w : Vec α) := R.add (R.add (R.mul u.x w.x) (R.mul u.y w.y)) (R.mul u.z w.z)
def wedge (u w : Vec α) : Vec α :=
  ⟨R.sub (R.mul u.y w.z) (R.mul u.z w.y), R.sub (R.mul u.z w.x) (R.mul u.x w.z), R.sub (R.mul u.x w.y) (R.mul u.y w.x)⟩
def act (u : Vec α) (X : Mat3 α) : Vec α :=
  ⟨dot R u ⟨X.a,X.d,X.g⟩,dot R u ⟨X.b,X.e,X.h⟩,dot R u ⟨X.c,X.f,X.i⟩⟩
def rows (u w z : Vec α) : Mat3 α := ⟨u.x,u.y,u.z,w.x,w.y,w.z,z.x,z.y,z.z⟩
def cofactor (X : Mat3 α) := rows (wedge R (row2 X) (row3 X))
  (wedge R (row3 X) (row1 X)) (wedge R (row1 X) (row2 X))
def det3 (X : Mat3 α) := dot R (row1 X) (wedge R (row2 X) (row3 X))
def e2_3 (X : Mat3 α) := Mat3.trace R (cofactor R X)
def charpoly2 (X : Mat2 α) (t : α) :=
  det2 R (Mat2.sub R (Mat2.smul R t (Mat2.identity R)) X)
def charpoly3 (X : Mat3 α) (t : α) :=
  det3 R (Mat3.sub R (Mat3.smul R t (Mat3.identity R)) X)

def H3 (x y z : α) : Mat3 α := ⟨R.zero,x,y,x,R.zero,z,y,z,R.zero⟩
def W (x y z : α) := R.add (R.add (R.sq x) (R.sq y)) (R.sq z)

def det4 (a b c d e f g h i j k l m n o p : α) :=
  R.sub (R.add (R.sub (R.mul a (det3 R ⟨f,g,h,j,k,l,n,o,p⟩)) (R.mul b (det3 R ⟨e,g,h,i,k,l,m,o,p⟩))) (R.mul c (det3 R ⟨e,f,h,i,j,l,m,n,p⟩))) (R.mul d (det3 R ⟨e,f,g,i,j,k,m,n,o⟩))
end Determinants

def Mat2.entries {α : Type} (X : Mat2 α) := [X.a,X.b,X.c,X.d]
def Mat3.entries {α : Type} (X : Mat3 α) := [X.a,X.b,X.c,X.d,X.e,X.f,X.g,X.h,X.i]
def Vec.entries {α : Type} (u : Vec α) := [u.x,u.y,u.z]

private abbrev X₂ := Mat2.vars 0
private abbrev Y₂ := Mat2.vars 4
private abbrev X₃ := Mat3.vars 0
private abbrev Y₃ := Mat3.vars 9
private abbrev Z₃ := Mat3.vars 18

section Laws
variable {α : Type} (R : CommRing α)

theorem det2_mul (X Y : Mat2 α) :
    det2 R (Mat2.mul R X Y) = R.mul (det2 R X) (det2 R Y) :=
  check R (X.entries ++ Y.entries) (det2 ops (Mat2.mul ops X₂ Y₂))
    (det2 ops X₂ * det2 ops Y₂) (by decide +kernel)

theorem det2_transpose (X : Mat2 α) : det2 R X.transpose = det2 R X := by
  change R.sub (R.mul X.a X.d) (R.mul X.c X.b) = _
  rw [R.mc X.c]; rfl

theorem det3_transpose (X : Mat3 α) : det3 R X.transpose = det3 R X :=
  check R X.entries (det3 ops (X₃).transpose) (det3 ops X₃) (by decide +kernel)

theorem minor_mul (u w a b : Vec α) :
    R.sub (R.mul (dot R u a) (dot R w b)) (R.mul (dot R u b) (dot R w a)) =
    dot R (wedge R u w) (wedge R a b) :=
  check R (u.entries ++ w.entries ++ a.entries ++ b.entries)
    (dot ops (row1 X₃) (row3 X₃) * dot ops (row2 X₃) (row1 Y₃) -
      dot ops (row1 X₃) (row1 Y₃) * dot ops (row2 X₃) (row3 X₃))
    (dot ops (wedge ops (row1 X₃) (row2 X₃)) (wedge ops (row3 X₃) (row1 Y₃)))
    (by decide +kernel)

theorem Vec.ext {u w : Vec α} (a : u.x = w.x) (b : u.y = w.y) (c : u.z = w.z) : u = w := by
  cases u; cases w; cases a; cases b; cases c; rfl

theorem wedge_act (u w : Vec α) (Y : Mat3 α) :
    wedge R (act R u Y) (act R w Y) = act R (wedge R u w) (cofactor R Y) :=
  by
  have cols : cofactor R Y.transpose = (cofactor R Y).transpose := by
    apply Mat3.ext <;> dsimp only [cofactor, Mat3.transpose, rows, wedge, row1, row2, row3, Ops.sub] <;>
      simp only [-eq_self, R.mc] <;> rfl
  change wedge R (act R u Y) (act R w Y) =
    act R (wedge R u w) (cofactor R Y).transpose.transpose
  rw [← cols]
  exact Vec.ext (minor_mul R u w (row2 Y.transpose) (row3 Y.transpose))
    (minor_mul R u w (row3 Y.transpose) (row1 Y.transpose))
    (minor_mul R u w (row1 Y.transpose) (row2 Y.transpose))

theorem cofactor_mul (X Y : Mat3 α) :
    cofactor R (Mat3.mul R X Y) = Mat3.mul R (cofactor R X) (cofactor R Y) := by
  change rows (wedge R (act R (row2 X) Y) (act R (row3 X) Y))
    (wedge R (act R (row3 X) Y) (act R (row1 X) Y))
    (wedge R (act R (row1 X) Y) (act R (row2 X) Y)) = _
  rw [wedge_act, wedge_act, wedge_act]; rfl

theorem dot_act (u w : Vec α) (Y : Mat3 α) :
    dot R (act R u Y) w = dot R u (act R w Y.transpose) :=
  check R (u.entries ++ w.entries ++ Y.entries)
    (dot ops (act ops (row1 X₃) (Mat3.vars 6)) (row2 X₃))
    (dot ops (row1 X₃) (act ops (row2 X₃) (Mat3.vars 6).transpose)) (by decide +kernel)

theorem adjugate_row (w : Vec α) (Y : Mat3 α) :
    act R (act R w (cofactor R Y)) Y.transpose =
      ⟨R.mul w.x (det3 R Y),R.mul w.y (det3 R Y),R.mul w.z (det3 R Y)⟩ := by
  let l := act ops (act ops (row1 Y₃) (cofactor ops X₃)) (X₃).transpose
  apply Vec.ext
  · exact check R (Y.entries ++ w.entries) l.x (v 9 * det3 ops X₃) (by decide +kernel)
  · exact check R (Y.entries ++ w.entries) l.y (v 10 * det3 ops X₃) (by decide +kernel)
  · exact check R (Y.entries ++ w.entries) l.z (v 11 * det3 ops X₃) (by decide +kernel)

theorem det3_mul (X Y : Mat3 α) :
    det3 R (Mat3.mul R X Y) = R.mul (det3 R X) (det3 R Y) := by
  change dot R (act R (row1 X) Y) (wedge R (act R (row2 X) Y) (act R (row3 X) Y)) = _
  rw [wedge_act, dot_act, adjugate_row]
  unfold det3 dot
  simp only [-eq_self, R.dm, R.ma]
  rfl


theorem mirror (t x y i : α) (h : R.add x y = i) :
    R.sub (R.mul (R.add t R.one) i) (R.mul R.two y) =
    R.neg (R.sub (R.mul (R.add (R.neg t) R.one) i) (R.mul R.two x)) := by
  rw [← h]
  exact check R [t,x,y] ((v 0+1)*(v 1+v 2)-(1+1)*v 2)
    (-((-v 0+1)*(v 1+v 2)-(1+1)*v 1)) (by decide +kernel)

namespace Mat2
theorem trace_comm (X Y : Mat2 α) : trace R (mul R X Y) = trace R (mul R Y X) :=
  check R (X.entries ++ Y.entries) (trace ops (mul ops X₂ Y₂))
    (trace ops (mul ops Y₂ X₂)) (by decide +kernel)

theorem characteristic (X : Mat2 α) (s t : α) :
    charpoly2 R (smul R s X) t =
      R.add (R.mul (R.sub t (R.mul s (trace R X))) t) (R.mul (R.mul s s) (det2 R X)) :=
  check R (X.entries ++ [t,s]) (charpoly2 ops (smul ops (v 5) X₂) (v 4))
    (((v 4) - (v 5) * trace ops X₂) * (v 4) +
      (v 5) * (v 5) * det2 ops X₂) (by decide +kernel)

theorem scaled_comm (X Y : Mat2 α) (s t : α) :
    charpoly2 R (smul R s (mul R X Y)) t = charpoly2 R (smul R s (mul R Y X)) t := by
  rw [characteristic, characteristic, trace_comm R X Y, det2_mul, det2_mul,
    R.mc (det2 R X) (det2 R Y)]

theorem charpoly_mul_comm (X Y : Mat2 α) (t : α) :
    charpoly2 R (mul R X Y) t = charpoly2 R (mul R Y X) t := by
  have one (A : Mat2 α) : smul R R.one A = A := by
    apply ext <;> exact R.om _
  have h := scaled_comm R X Y R.one t
  rw [one, one] at h
  exact h

theorem hollow (U : Mat2 α)
    (ha : R.mul R.two (gram R U).a = R.one) (hd : R.mul R.two (gram R U).d = R.one) :
    (corner R U).a = R.zero ∧ (corner R U).d = R.zero ∧
    trace R (corner R U) = R.zero := by

  have ea : (corner R U).a = R.zero :=
    (congrArg (fun x => R.add x (R.neg R.one)) ha).trans (R.an _)
  have ed : (corner R U).d = R.zero :=
    (congrArg (fun x => R.add x (R.neg R.one)) hd).trans (R.an _)
  refine ⟨ea,ed,?_⟩
  unfold trace
  rw [ea, ed, R.az]

theorem shift (U : Mat2 α) (t : α) :
    charpoly2 R (corner R U) t = charpoly2 R (smul R R.two (gram R U)) (R.add t R.one) := by
  apply congrArg (det2 R.toOps)
  have step (x i : α) : R.sub (R.mul t i) (R.sub x i) = R.sub (R.mul (R.add t R.one) i) x := by
    unfold Ops.sub
    rw [R.negSum, R.nn, R.dm, R.om, R.aa, R.ac i]
  apply ext <;> exact step _ _

theorem gram_shift (U : Mat2 α) (mu : α) :
    charpoly2 R (smul R R.two (gram R U)) (R.mul R.two mu) =
    charpoly2 R (corner R U) (R.sub (R.mul R.two mu) R.one) := by
  rw [shift, Ops.sub, R.aa, R.na, R.az]

theorem dual (U : Mat2 α) (t : α) :
    charpoly2 R (corner R U) t =
      charpoly2 R (smul R R.two (mul R U.transpose U)) (R.add t R.one) :=
  (shift R U t).trans (scaled_comm R U U.transpose _ _)

theorem reflected_matrix (X Y : Mat2 α) (h : add R X Y = identity R) (t : α) :
    sub R (smul R (R.add t R.one) (identity R)) (smul R R.two Y) =
    neg R (sub R (smul R (R.add (R.neg t) R.one) (identity R)) (smul R R.two X)) := by
  apply ext

  · exact mirror R t _ _ _ (congrArg Mat2.a h)
  · exact mirror R t _ _ _ (congrArg Mat2.b h)
  · exact mirror R t _ _ _ (congrArg Mat2.c h)
  · exact mirror R t _ _ _ (congrArg Mat2.d h)

theorem det_neg (X : Mat2 α) : det2 R (neg R X) = det2 R X :=
  check R X.entries (det2 ops (neg ops X₂)) (det2 ops X₂) (by decide +kernel)

theorem reflection (U V : Mat2 α) (h : Tight R U V) (t : α) :
    charpoly2 R (corner R V) t = charpoly2 R (corner R U) (R.neg t) := by
  rw [dual, dual]
  unfold charpoly2
  rw [reflected_matrix R _ _ h, det_neg]
end Mat2


namespace Mat3
theorem trace_comm (X Y : Mat3 α) : trace R (mul R X Y) = trace R (mul R Y X) :=
  check R (X.entries ++ Y.entries) (trace ops (mul ops X₃ Y₃))
    (trace ops (mul ops Y₃ X₃)) (by decide +kernel)

theorem e2_comm (X Y : Mat3 α) :
    e2_3 R (mul R X Y) = e2_3 R (mul R Y X) := by
  unfold e2_3
  rw [cofactor_mul, cofactor_mul, trace_comm]

theorem characteristic (X : Mat3 α) (s t : α) :
    charpoly3 R (smul R s X) t =
      R.sub (R.mul (R.add (R.mul (R.sub t (R.mul s (trace R X))) t) (R.mul (R.mul s s) (e2_3 R X))) t) (R.mul (R.mul (R.mul s s) s) (det3 R X)) :=
  check R (X.entries ++ [t,s]) (charpoly3 ops (smul ops (v 10) X₃) (v 9))
    ((((v 9) - (v 10) * trace ops X₃) * (v 9) + (v 10) * (v 10) * e2_3 ops X₃) * (v 9) -
      (v 10) * (v 10) * (v 10) * det3 ops X₃) (by decide +kernel)

theorem scaled_comm (X Y : Mat3 α) (s t : α) :
    charpoly3 R (smul R s (mul R X Y)) t = charpoly3 R (smul R s (mul R Y X)) t := by
  rw [characteristic, characteristic, trace_comm R X Y, e2_comm R X Y, det3_mul, det3_mul,
    R.mc (det3 R X) (det3 R Y)]

theorem charpoly_mul_comm (X Y : Mat3 α) (t : α) :
    charpoly3 R (mul R X Y) t = charpoly3 R (mul R Y X) t := by
  have one (A : Mat3 α) : smul R R.one A = A := by
    apply ext <;> exact R.om _
  have h := scaled_comm R X Y R.one t
  rw [one, one] at h
  exact h

theorem hollow (U : Mat3 α)
    (ha : R.mul R.two (gram R U).a = R.one) (he : R.mul R.two (gram R U).e = R.one) (hi : R.mul R.two (gram R U).i = R.one) :
    (corner R U).a = R.zero ∧ (corner R U).e = R.zero ∧ (corner R U).i = R.zero ∧
    trace R (corner R U) = R.zero := by

  have ea : (corner R U).a = R.zero :=
    (congrArg (fun x => R.add x (R.neg R.one)) ha).trans (R.an _)
  have ee : (corner R U).e = R.zero :=
    (congrArg (fun x => R.add x (R.neg R.one)) he).trans (R.an _)
  have ei : (corner R U).i = R.zero :=
    (congrArg (fun x => R.add x (R.neg R.one)) hi).trans (R.an _)
  refine ⟨ea,ee,ei,?_⟩
  unfold trace
  rw [ea, ee, ei, R.az, R.az]

theorem shift (U : Mat3 α) (t : α) :
    charpoly3 R (corner R U) t = charpoly3 R (smul R R.two (gram R U)) (R.add t R.one) := by
  apply congrArg (det3 R.toOps)
  have step (x i : α) : R.sub (R.mul t i) (R.sub x i) = R.sub (R.mul (R.add t R.one) i) x := by
    unfold Ops.sub
    rw [R.negSum, R.nn, R.dm, R.om, R.aa, R.ac i]
  apply ext <;> exact step _ _

theorem gram_shift (U : Mat3 α) (mu : α) :
    charpoly3 R (smul R R.two (gram R U)) (R.mul R.two mu) =
    charpoly3 R (corner R U) (R.sub (R.mul R.two mu) R.one) := by
  rw [shift, Ops.sub, R.aa, R.na, R.az]

theorem dual (U : Mat3 α) (t : α) :
    charpoly3 R (corner R U) t =
      charpoly3 R (smul R R.two (mul R U.transpose U)) (R.add t R.one) :=
  (shift R U t).trans (scaled_comm R U U.transpose _ _)

theorem reflected_matrix (X Y : Mat3 α) (h : add R X Y = identity R) (t : α) :
    sub R (smul R (R.add t R.one) (identity R)) (smul R R.two Y) =
    neg R (sub R (smul R (R.add (R.neg t) R.one) (identity R)) (smul R R.two X)) := by
  apply ext

  · exact mirror R t _ _ _ (congrArg Mat3.a h)
  · exact mirror R t _ _ _ (congrArg Mat3.b h)
  · exact mirror R t _ _ _ (congrArg Mat3.c h)
  · exact mirror R t _ _ _ (congrArg Mat3.d h)
  · exact mirror R t _ _ _ (congrArg Mat3.e h)
  · exact mirror R t _ _ _ (congrArg Mat3.f h)
  · exact mirror R t _ _ _ (congrArg Mat3.g h)
  · exact mirror R t _ _ _ (congrArg Mat3.h h)
  · exact mirror R t _ _ _ (congrArg Mat3.i h)

theorem det_neg (X : Mat3 α) : det3 R (neg R X) = R.neg (det3 R X) :=
  check R X.entries (det3 ops (neg ops X₃)) (-det3 ops X₃) (by decide +kernel)

theorem reflection (U V : Mat3 α) (h : Tight R U V) (t : α) :
    charpoly3 R (corner R V) t = R.neg (charpoly3 R (corner R U) (R.neg t)) := by
  rw [dual, dual]
  unfold charpoly3
  rw [reflected_matrix R _ _ h, det_neg]
end Mat3


theorem paired_hollow_det (m n x y z w : α) :
    det4 R R.zero m x y m R.zero z w x z R.zero n y w n R.zero =
    R.sub (R.add (R.mul (R.sq m) (R.sq n)) (R.sq (R.sub (R.mul x w) (R.mul y z)))) (R.mul (R.mul (R.mul R.two m) n) (R.add (R.mul x w) (R.mul y z))) :=
  check R [m,n,x,y,z,w]
    (det4 ops 0 (v 0) (v 2) (v 3) (v 0) 0 (v 4) (v 5)
      (v 2) (v 4) 0 (v 1) (v 3) (v 5) (v 1) 0)
    (ops.sq (v 0)*ops.sq (v 1)+ops.sq (v 2*v 5-v 3*v 4)-
      (1+1)*v 0*v 1*(v 2*v 5+v 3*v 4)) (by decide +kernel)

theorem hollow_cubic (x y z t : α) :
    charpoly3 R (H3 R x y z) t =
    R.sub (R.sub (R.mul (R.mul t t) t) (R.mul (W R x y z) t)) (R.mul (R.mul (R.mul R.two x) y) z) :=
  check R [x,y,z,t] (charpoly3 ops (H3 ops (v 0) (v 1) (v 2)) (v 3))
    (v 3*v 3*v 3-W ops (v 0) (v 1) (v 2)*v 3-(1+1)*v 0*v 1*v 2) (by decide +kernel)

theorem hollow_det (x y z : α) : det3 R (H3 R x y z) = R.mul (R.mul (R.mul R.two x) y) z :=
  check R [x,y,z] (det3 ops (H3 ops (v 0) (v 1) (v 2)))
    ((1+1)*v 0*v 1*v 2) (by decide +kernel)

theorem complementary_det (U V : Mat3 α) (h : Mat3.Tight R U V) :
    det3 R (Mat3.corner R V) = R.neg (det3 R (Mat3.corner R U)) := by
  have atZero (X : Mat3 α) : charpoly3 R X R.zero = R.neg (det3 R X) := by
    rw [← Mat3.det_neg]
    apply congrArg (det3 R.toOps)
    apply Mat3.ext <;> dsimp only [Mat3.sub, Mat3.add, Mat3.neg, Mat3.smul] <;> rw [R.zm, R.za]
  have e := Mat3.reflection R U V h R.zero
  rw [R.nz, atZero, atZero] at e
  exact (R.nn _).symm.trans ((congrArg R.neg e).trans (R.nn _))

theorem complementary_W (U V : Mat3 α) (h : Mat3.Tight R U V)
    (x y z a b c : α) (hu : Mat3.corner R U = H3 R x y z)
    (hv : Mat3.corner R V = H3 R a b c) : W R a b c = W R x y z := by
  have d := complementary_det R U V h
  rw [hu, hv, hollow_det, hollow_det] at d
  have e := Mat3.reflection R U V h R.one
  rw [hu, hv, hollow_cubic, hollow_cubic, d] at e
  let f := fun t => R.sub (R.add R.one (R.mul (R.mul (R.mul R.two x) y) z)) t
  have left (w p : α) : R.sub (R.add R.one p) (R.sub (R.sub (R.mul (R.mul R.one R.one) R.one) (R.mul w R.one)) (R.neg p)) = w :=
    check R [w,p] (1+v 1-(1*1*1-v 0*1- -v 1)) (v 0) (by decide +kernel)
  have right (w p : α) : R.sub (R.add R.one p) (R.neg
      (R.sub (R.sub (R.mul (R.mul (R.neg R.one) (R.neg R.one)) (R.neg R.one)) (R.mul w (R.neg R.one))) p)) = w :=
    check R [w,p] (1+v 1- -(-1 * -1 * -1-v 0 * -1-v 1)) (v 0) (by decide +kernel)
  exact (left _ _).symm.trans ((congrArg f e).trans (right _ _))

/-! ## Family B. Polarization, pinching and congruence -/
end Laws

section Mixed
variable {α : Type} (R : Ops α)

def mixedDisc2 (A B : Mat2 α) :=
  R.sub (R.sub (R.add (R.mul A.a B.d) (R.mul A.d B.a)) (R.mul A.b B.c)) (R.mul A.c B.b)
def rotation (c s : α) : Mat2 α := ⟨c,R.neg s,s,c⟩
def Mat2.congr (T X : Mat2 α) := Mat2.mul R (Mat2.mul R T X) T.transpose
def Mat3.congr (T X : Mat3 α) := Mat3.mul R (Mat3.mul R T X) T.transpose

open Mat3 in
def mixedDisc3 (A B C : Mat3 α) :=
  R.add (R.add (R.add (R.sub (R.sub (R.sub (det3 R (add R (add R A B) C)) (det3 R (add R A B))) (det3 R (add R A C))) (det3 R (add R B C))) (det3 R A)) (det3 R B)) (det3 R C)

def polarRow (A B C : Mat3 α) := det3 R (rows (row1 A) (row2 B) (row3 C))
def sixTerms (A B C : Mat3 α) :=
  R.add (R.add (R.add (R.add (R.add (polarRow R A B C) (polarRow R A C B)) (polarRow R B A C)) (polarRow R B C A)) (polarRow R C A B)) (polarRow R C B A)
def var3 (A : Mat3 α) := R.mul R.two (e2_3 R A)
def deviation (s : α) (A B C : Mat3 α) :=
  R.sub (R.add (R.add (Mat3.frobSq R A) (Mat3.frobSq R B)) (Mat3.frobSq R C)) (R.sq s)
end Mixed

section MixedLaws
variable {α : Type} (R : CommRing α)

open Mat2 in
theorem mixedDisc2_polar (A B : Mat2 α) :
    mixedDisc2 R A B = R.sub (R.sub (det2 R (add R A B)) (det2 R A)) (det2 R B) :=
  check R (A.entries ++ B.entries) (mixedDisc2 ops X₂ Y₂)
    (det2 ops (add ops X₂ Y₂)-det2 ops X₂-det2 ops Y₂) (by decide +kernel)

theorem mixedDisc2_symm (A B : Mat2 α) : mixedDisc2 R A B = mixedDisc2 R B A :=
  check R (A.entries ++ B.entries) (mixedDisc2 ops X₂ Y₂) (mixedDisc2 ops Y₂ X₂)
    (by decide +kernel)

theorem mixedDisc2_self (A : Mat2 α) : mixedDisc2 R A A = R.mul R.two (det2 R A) :=
  check R A.entries (mixedDisc2 ops X₂ X₂) ((1+1)*det2 ops X₂) (by decide +kernel)

theorem mixedDisc2_trace (A : Mat2 α) : mixedDisc2 R (Mat2.identity R) A = Mat2.trace R A :=
  check R A.entries (mixedDisc2 ops (Mat2.identity ops) X₂) (Mat2.trace ops X₂)
    (by decide +kernel)

theorem permanent2 (a b c d : α) :
    mixedDisc2 R (Mat2.diag R a b) (Mat2.diag R c d) = R.add (R.mul a d) (R.mul b c) :=
  check R [a,b,c,d] (mixedDisc2 ops (Mat2.diag ops (v 0) (v 1)) (Mat2.diag ops (v 2) (v 3)))
    (v 0*v 3+v 1*v 2) (by decide +kernel)

theorem pinch_gap (A B : Mat2 α) (ha : A.transpose = A) (hb : B.transpose = B) :
    R.sub (mixedDisc2 R A B) (mixedDisc2 R (Mat2.pinch R A) (Mat2.pinch R B)) =
    R.neg (R.mul (R.mul R.two A.b) B.b) := by
  have a : A.c = A.b := congrArg Mat2.b ha
  have b : B.c = B.b := congrArg Mat2.b hb
  unfold Mat2.pinch
  rw [permanent2, mixedDisc2, a, b]
  exact check R [R.mul A.a B.d,R.mul A.d B.a,A.b,B.b]
    (v 0+v 1-v 2*v 3-v 2*v 3-(v 0+v 1)) (-((1+1)*v 2*v 3)) (by decide +kernel)

theorem pinch_positive (A B : Mat2 α) (ha : A.transpose = A) (hb : B.transpose = B)
    (h : B.b = R.neg A.b) :
    R.sub (mixedDisc2 R A B) (mixedDisc2 R (Mat2.pinch R A) (Mat2.pinch R B)) = R.mul R.two (R.sq A.b) := by
  rw [pinch_gap R A B ha hb, h, R.mn, R.nn, R.ma]; rfl

theorem rotation_gap (a b m n c s : α) (h : R.add (R.sq c) (R.sq s) = R.one) :
    mixedDisc2 R (Mat2.diag R a b) (Mat2.congr R (rotation R c s) (Mat2.diag R m n)) =
    R.add (R.add (R.mul a n) (R.mul b m)) (R.mul (R.mul (R.sub a b) (R.sub m n)) (R.sq s)) := by
  have e := check R [a,b,m,n,c,s]
    (mixedDisc2 ops (Mat2.diag ops (v 0) (v 1))
      (Mat2.congr ops (rotation ops (v 4) (v 5)) (Mat2.diag ops (v 2) (v 3))))
    ((v 0*v 3+v 1*v 2)*(ops.sq (v 4)+ops.sq (v 5))+
      (v 0-v 1)*(v 2-v 3)*ops.sq (v 5)) (by decide +kernel)
  exact e.trans (congrArg (fun x => R.add x (R.mul (R.mul (R.sub a b) (R.sub m n)) (R.sq s)))
    ((congrArg (R.mul (R.add (R.mul a n) (R.mul b m))) h).trans (R.mo _)))


theorem stability2 (A B : Mat2 α) (s : α) (ha : A.transpose = A)
    (hs : Mat2.add R A B = Mat2.smul R s (Mat2.identity R)) (ht : Mat2.trace R A = s) :
    R.mul R.two (mixedDisc2 R A B) =
    R.add (R.sq s) (R.sub (R.mul R.two (Mat2.frobSq R A)) (R.sq s)) := by
  have diff (x y z : α) (h : R.add x y = z) : y = R.sub z x := by
    rw [← h, R.ac x y, Ops.sub, R.aa, R.an, R.az]
  have h : B = Mat2.sub R (Mat2.smul R s (Mat2.identity R)) A :=
    Mat2.ext (diff _ _ _ (congrArg Mat2.a hs)) (diff _ _ _ (congrArg Mat2.b hs))
      (diff _ _ _ (congrArg Mat2.c hs)) (diff _ _ _ (congrArg Mat2.d hs))
  have a : A.c = A.b := congrArg Mat2.b ha
  rw [h, ← ht]
  have e : A = (⟨A.a,A.b,A.b,A.d⟩ : Mat2 α) := Mat2.ext rfl rfl a rfl
  rw [e]
  let X : Mat2 E := ⟨v 0,v 1,v 1,v 2⟩
  let t := Mat2.trace ops X
  exact check R [A.a,A.b,A.d]
    ((1+1)*mixedDisc2 ops X (Mat2.sub ops (Mat2.smul ops t (Mat2.identity ops)) X))
    (ops.sq t+((1+1)*Mat2.frobSq ops X-ops.sq t)) (by decide +kernel)

theorem sum2_dist (a b x y z w : α) :
    R.add (R.mul a (R.add x y)) (R.mul b (R.add z w)) = R.add (R.add (R.mul a x) (R.mul b z)) (R.add (R.mul a y) (R.mul b w)) := by
  rw [R.md, R.md, R.aa, R.aa, R.swap (R.mul a y)]

theorem sum2_dist' (a b x y z w : α) :
    R.add (R.mul (R.add x y) a) (R.mul (R.add z w) b) = R.add (R.add (R.mul x a) (R.mul z b)) (R.add (R.mul y a) (R.mul w b)) := by
  rw [R.dm, R.dm, R.aa, R.aa, R.swap (R.mul y a)]

theorem sum3_dist (a b c x y z w u v : α) :
    R.add (R.add (R.mul a (R.add x y)) (R.mul b (R.add z w))) (R.mul c (R.add u v)) =
    R.add (R.add (R.add (R.mul a x) (R.mul b z)) (R.mul c u)) (R.add (R.add (R.mul a y) (R.mul b w)) (R.mul c v)) := by
  rw [sum2_dist, R.md, R.aa, R.aa _ (R.mul c u), R.swap _ (R.mul c u)]

theorem sum3_dist' (a b c x y z w u v : α) :
    R.add (R.add (R.mul (R.add x y) a) (R.mul (R.add z w) b)) (R.mul (R.add u v) c) =
    R.add (R.add (R.add (R.mul x a) (R.mul z b)) (R.mul u c)) (R.add (R.add (R.mul y a) (R.mul w b)) (R.mul v c)) := by
  rw [sum2_dist', R.dm, R.aa, R.aa _ (R.mul u c), R.swap _ (R.mul u c)]


namespace Mat2
theorem mul_add (X Y Z : Mat2 α) : mul R X (add R Y Z) = add R (mul R X Y) (mul R X Z) := by
  apply ext <;> exact sum2_dist R _ _ _ _ _ _
theorem add_mul (X Y Z : Mat2 α) : mul R (add R X Y) Z = add R (mul R X Z) (mul R Y Z) := by
  apply ext <;> exact sum2_dist' R _ _ _ _ _ _
theorem congr_add (T X Y : Mat2 α) :
    congr R T (add R X Y) = add R (congr R T X) (congr R T Y) := by
  unfold congr
  rw [mul_add, add_mul]

theorem det_congr (T X : Mat2 α) : det2 R (congr R T X) = R.mul (R.sq (det2 R T)) (det2 R X) := by
  unfold congr Ops.sq
  rw [det2_mul, det2_mul, det2_transpose, R.ma, R.mc (det2 R X), ← R.ma]
end Mat2


namespace Mat3
theorem mul_add (X Y Z : Mat3 α) : mul R X (add R Y Z) = add R (mul R X Y) (mul R X Z) := by
  apply ext <;> exact sum3_dist R _ _ _ _ _ _ _ _ _
theorem add_mul (X Y Z : Mat3 α) : mul R (add R X Y) Z = add R (mul R X Z) (mul R Y Z) := by
  apply ext <;> exact sum3_dist' R _ _ _ _ _ _ _ _ _
theorem congr_add (T X Y : Mat3 α) :
    congr R T (add R X Y) = add R (congr R T X) (congr R T Y) := by
  unfold congr
  rw [mul_add, add_mul]

theorem det_congr (T X : Mat3 α) : det3 R (congr R T X) = R.mul (R.sq (det3 R T)) (det3 R X) := by
  unfold congr Ops.sq
  rw [det3_mul, det3_mul, det3_transpose, R.ma, R.mc (det3 R X), ← R.ma]
end Mat3


theorem mixedDisc2_congr (T A B : Mat2 α) :
    mixedDisc2 R (Mat2.congr R T A) (Mat2.congr R T B) =
    R.mul (R.sq (det2 R T)) (mixedDisc2 R A B) := by
  rw [mixedDisc2_polar, mixedDisc2_polar, ← Mat2.congr_add,
    Mat2.det_congr, Mat2.det_congr, Mat2.det_congr]
  unfold Ops.sub
  rw [R.md, R.md, R.mn, R.mn]

theorem mixedDisc3_congr (T A B C : Mat3 α) :
    mixedDisc3 R (Mat3.congr R T A) (Mat3.congr R T B) (Mat3.congr R T C) =
    R.mul (R.sq (det3 R T)) (mixedDisc3 R A B C) := by
  unfold mixedDisc3
  simp only [-eq_self, ← Mat3.congr_add, Mat3.det_congr, Ops.sub, R.md, R.mn]
  rfl

theorem polar_add1 (A B C D : Mat3 α) :
    polarRow R (Mat3.add R A D) B C = R.add (polarRow R A B C) (polarRow R D B C) :=
  check R (A.entries ++ B.entries ++ C.entries ++ D.entries)
    (polarRow ops (Mat3.add ops X₃ (Mat3.vars 27)) Y₃ Z₃)
    (polarRow ops X₃ Y₃ Z₃ + polarRow ops (Mat3.vars 27) Y₃ Z₃) (by decide +kernel)

theorem polar_add2 (A B C D : Mat3 α) :
    polarRow R A (Mat3.add R B D) C = R.add (polarRow R A B C) (polarRow R A D C) :=
  check R (A.entries ++ B.entries ++ C.entries ++ D.entries)
    (polarRow ops X₃ (Mat3.add ops Y₃ (Mat3.vars 27)) Z₃)
    (polarRow ops X₃ Y₃ Z₃ + polarRow ops X₃ (Mat3.vars 27) Z₃) (by decide +kernel)

theorem polar_add3 (A B C D : Mat3 α) :
    polarRow R A B (Mat3.add R C D) = R.add (polarRow R A B C) (polarRow R A B D) :=
  check R (A.entries ++ B.entries ++ C.entries ++ D.entries)
    (polarRow ops X₃ Y₃ (Mat3.add ops Z₃ (Mat3.vars 27)))
    (polarRow ops X₃ Y₃ Z₃ + polarRow ops X₃ Y₃ (Mat3.vars 27)) (by decide +kernel)

theorem mixedDisc3_expand (A B C : Mat3 α) : mixedDisc3 R A B C = sixTerms R A B C := by
  have diag (X : Mat3 α) : det3 R X = polarRow R X X X := rfl
  unfold mixedDisc3 sixTerms
  simp only [-eq_self, diag, polar_add1]
  simp only [-eq_self, polar_add2]
  simp only [-eq_self, polar_add3]
  let p := polarRow R.toOps
  exact check R
    [p A A A, p A A B, p A A C,
     p A B A, p A B B, p A B C,
     p A C A, p A C B, p A C C,
     p B A A, p B A B, p B A C,
     p B B A, p B B B, p B B C,
     p B C A, p B C B, p B C C,
     p C A A, p C A B, p C A C,
     p C B A, p C B B, p C B C,
     p C C A, p C C B, p C C C]
    (((((((v 0+v 1)+v 2)+((v 3+v 4)+v 5))+((v 6+v 7)+v 8))+((((v 9+v 10)+v 11)+((v 12+v 13)+v 14))+((v 15+v 16)+v 17)))+((((v 18+v 19)+v 20)+((v 21+v 22)+v 23))+((v 24+v 25)+v 26))) -
      (((v 0+v 1)+(v 3+v 4))+((v 9+v 10)+(v 12+v 13))) - (((v 0+v 2)+(v 6+v 8))+((v 18+v 20)+(v 24+v 26))) - (((v 13+v 14)+(v 16+v 17))+((v 22+v 23)+(v 25+v 26))) +
      v 0+v 13+v 26)
    (v 5+v 7+v 11+v 15+v 19+v 21) (by decide +kernel)

theorem mixedDisc3_swap12 (A B C : Mat3 α) :
    mixedDisc3 R A B C = mixedDisc3 R B A C := by
  rw [mixedDisc3_expand, mixedDisc3_expand]
  let p := polarRow R.toOps
  exact check R [p A B C,p A C B,p B A C,p B C A,p C A B,p C B A]
    (v 0+v 1+v 2+v 3+v 4+v 5) (v 2+v 3+v 0+v 1+v 5+v 4) (by decide +kernel)

theorem mixedDisc3_swap23 (A B C : Mat3 α) :
    mixedDisc3 R A B C = mixedDisc3 R A C B := by
  rw [mixedDisc3_expand, mixedDisc3_expand]
  let p := polarRow R.toOps
  exact check R [p A B C,p A C B,p B A C,p B C A,p C A B,p C B A]
    (v 0+v 1+v 2+v 3+v 4+v 5) (v 1+v 0+v 4+v 5+v 2+v 3) (by decide +kernel)

open Mat3 in
theorem permanent3 (a b c d e f g h i : α) :
    mixedDisc3 R (diag R a b c) (diag R d e f) (diag R g h i) =
    R.add (R.add (R.add (R.add (R.add (R.mul (R.mul a e) i) (R.mul (R.mul a f) h)) (R.mul (R.mul b d) i)) (R.mul (R.mul b f) g)) (R.mul (R.mul c d) h)) (R.mul (R.mul c e) g) := by
  rw [mixedDisc3_expand]
  exact check R [a,b,c,d,e,f,g,h,i]
    (sixTerms ops (diag ops (v 0) (v 1) (v 2)) (diag ops (v 3) (v 4) (v 5))
      (diag ops (v 6) (v 7) (v 8)))
    (v 0*v 4*v 8+v 0*v 5*v 7+v 1*v 3*v 8+v 1*v 5*v 6+v 2*v 3*v 7+v 2*v 4*v 6)
    (by decide +kernel)

theorem mixedDisc3_e1 (S : Mat3 α) :
    mixedDisc3 R (Mat3.identity R) (Mat3.identity R) S = R.mul R.two (Mat3.trace R S) := by
  rw [mixedDisc3_expand]
  exact check R S.entries (sixTerms ops (Mat3.identity ops) (Mat3.identity ops) X₃)
    ((1+1)*Mat3.trace ops X₃) (by decide +kernel)

theorem mixedDisc3_e2 (S : Mat3 α) :
    mixedDisc3 R (Mat3.identity R) S S = R.mul R.two (e2_3 R S) := by
  rw [mixedDisc3_expand]
  exact check R S.entries (sixTerms ops (Mat3.identity ops) X₃ X₃)
    ((1+1)*e2_3 ops X₃) (by decide +kernel)

theorem mixedDisc3_e3 (S : Mat3 α) : mixedDisc3 R S S S = R.mul (six R) (det3 R S) := by
  rw [mixedDisc3_expand]
  exact check R [det3 R S] (v 0+v 0+v 0+v 0+v 0+v 0) ((1+1+1+(1+1+1))*v 0)
    (by decide +kernel)

theorem variance_trace (A : Mat3 α) (h : A.transpose = A) :
    var3 R A = R.sub (R.sq (Mat3.trace R A)) (Mat3.frobSq R A) := by
  unfold Mat3.frobSq
  rw [h]
  exact check R A.entries ((1+1)*e2_3 ops X₃)
    (ops.sq (Mat3.trace ops X₃)-Mat3.trace ops (Mat3.mul ops X₃ X₃)) (by decide +kernel)

theorem variance_s (A : Mat3 α) (s : α) (h : A.transpose = A) (t : Mat3.trace R A = s) :
    var3 R A = R.sub (R.sq s) (Mat3.frobSq R A) := by rw [variance_trace R A h, t]

theorem variance_sum (A B C : Mat3 α) (s : α)
    (ha : A.transpose = A) (hb : B.transpose = B) (hc : C.transpose = C)
    (ta : Mat3.trace R A = s) (tb : Mat3.trace R B = s) (tc : Mat3.trace R C = s) :
    R.add (R.add (R.add (deviation R s A B C) (var3 R A)) (var3 R B)) (var3 R C) = R.mul R.two (R.sq s) := by
  rw [variance_s R A s ha ta, variance_s R B s hb tb, variance_s R C s hc tc]
  exact check R [Mat3.frobSq R A,Mat3.frobSq R B,Mat3.frobSq R C,R.sq s]
    (v 0+v 1+v 2-v 3+(v 3-v 0)+(v 3-v 1)+(v 3-v 2)) ((1+1)*v 3) (by decide +kernel)
end MixedLaws


/-! ## Certified algebraic witnesses (Family A & Family B) -/
namespace Witnesses
open Polynomial

/-! ### Witness A1: 6x3 Icosahedral equal-norm tight frame over Z[sqrt(5)] -/
def z5 (a b : Int) : ZSqrt5 := ⟨a, b⟩

def icoTop : Mat3 ZSqrt5 :=
  ⟨z5 0 0, z5 2 0, z5 1 1,
   z5 0 0, z5 2 0, z5 (-1) (-1),
   z5 2 0, z5 1 1, z5 0 0⟩

def icoBot : Mat3 ZSqrt5 :=
  ⟨z5 2 0, z5 (-1) (-1), z5 0 0,
   z5 1 1, z5 0 0, z5 2 0,
   z5 (-1) (-1), z5 0 0, z5 2 0⟩

def icoColNorm : ZSqrt5 := z5 20 4
def icoRowNorm : ZSqrt5 := z5 10 2
def icoScaleC : ZSqrt5 := z5 4 4

def icoCA : Mat3 Int := ⟨0, -1, 1,  -1, 0, 1,  1, 1, 0⟩
def icoCB : Mat3 Int := ⟨-1, 1, 1,  -1, -1, -1,  -1, 1, -1⟩
def icoCD : Mat3 Int := ⟨0, 1, -1,  1, 0, -1,  -1, -1, 0⟩

def liftZ5 (M : Mat3 Int) : Mat3 ZSqrt5 :=
  ⟨z5 M.a 0, z5 M.b 0, z5 M.c 0,
   z5 M.d 0, z5 M.e 0, z5 M.f 0,
   z5 M.g 0, z5 M.h 0, z5 M.i 0⟩

theorem ico_frame_tight :
    Mat3.add sqrt5Ring.toOps
      (Mat3.mul sqrt5Ring.toOps icoTop.transpose icoTop)
      (Mat3.mul sqrt5Ring.toOps icoBot.transpose icoBot) =
    Mat3.diag sqrt5Ring.toOps icoColNorm icoColNorm icoColNorm := rfl

theorem ico_row_norms_equal :
    let gTop := Mat3.gram sqrt5Ring.toOps icoTop
    let gBot := Mat3.gram sqrt5Ring.toOps icoBot
    gTop.a = icoRowNorm ∧ gTop.e = icoRowNorm ∧ gTop.i = icoRowNorm ∧
    gBot.a = icoRowNorm ∧ gBot.e = icoRowNorm ∧ gBot.i = icoRowNorm :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ico_conference_bridge :
    Mat3.sub sqrt5Ring.toOps
      (Mat3.smul sqrt5Ring.toOps (z5 2 0) (Mat3.gram sqrt5Ring.toOps icoTop))
      (Mat3.diag sqrt5Ring.toOps icoColNorm icoColNorm icoColNorm) =
      Mat3.smul sqrt5Ring.toOps icoScaleC (liftZ5 icoCA) ∧
    Mat3.smul sqrt5Ring.toOps (z5 2 0) (Mat3.mul sqrt5Ring.toOps icoTop icoBot.transpose) =
      Mat3.smul sqrt5Ring.toOps icoScaleC (liftZ5 icoCB) ∧
    Mat3.sub sqrt5Ring.toOps
      (Mat3.smul sqrt5Ring.toOps (z5 2 0) (Mat3.gram sqrt5Ring.toOps icoBot))
      (Mat3.diag sqrt5Ring.toOps icoColNorm icoColNorm icoColNorm) =
      Mat3.smul sqrt5Ring.toOps icoScaleC (liftZ5 icoCD) :=
  ⟨rfl, rfl, rfl⟩

theorem ico_conference_hollow_symm :
    icoCA.transpose = icoCA ∧ icoCD.transpose = icoCD ∧
    icoCA.a = 0 ∧ icoCA.e = 0 ∧ icoCA.i = 0 ∧
    icoCD.a = 0 ∧ icoCD.e = 0 ∧ icoCD.i = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ico_conference_involution :
    Mat3.add intRing.toOps (Mat3.mul intRing.toOps icoCA icoCA)
      (Mat3.mul intRing.toOps icoCB icoCB.transpose) =
      Mat3.smul intRing.toOps 5 (Mat3.identity intRing.toOps) ∧
    Mat3.add intRing.toOps (Mat3.mul intRing.toOps icoCD icoCD)
      (Mat3.mul intRing.toOps icoCB.transpose icoCB) =
      Mat3.smul intRing.toOps 5 (Mat3.identity intRing.toOps) ∧
    Mat3.add intRing.toOps (Mat3.mul intRing.toOps icoCA icoCB)
      (Mat3.mul intRing.toOps icoCB icoCD) =
      Mat3.diag intRing.toOps 0 0 0 :=
  ⟨rfl, rfl, rfl⟩

theorem ico_complementary_dets :
    det3 intRing.toOps icoCA = -2 ∧ det3 intRing.toOps icoCD = 2 ∧
    det3 intRing.toOps icoCA = -(det3 intRing.toOps icoCD) :=
  ⟨rfl, rfl, rfl⟩

theorem ico_charpoly_A (t : Int) :
    charpoly3 intRing.toOps icoCA t = (t + 2) * (t - 1) * (t - 1) :=
  check intRing [t]
    (charpoly3 ops (Mat3.mk 0 (-1) 1 (-1) 0 1 1 1 0) (v 0))
    ((v 0 + (1 + 1)) * (v 0 - 1) * (v 0 - 1))
    (by decide +kernel)

theorem ico_charpoly_D (t : Int) :
    charpoly3 intRing.toOps icoCD t = (t - 2) * (t + 1) * (t + 1) :=
  check intRing [t]
    (charpoly3 ops (Mat3.mk 0 1 (-1) 1 0 (-1) (-1) (-1) 0) (v 0))
    ((v 0 - (1 + 1)) * (v 0 + 1) * (v 0 + 1))
    (by decide +kernel)

/-! ### Witness A2: Exact 64-bit integer brackets for sqrt(5), sin(pi/5), and sharp 6x3 floor -/
theorem sqrt5_bracket_exact :
    (223606797 : Int) * 223606797 < 5 * 100000000 * 100000000 ∧
    5 * 100000000 * 100000000 < (223606798 : Int) * 223606798 :=
  by decide +kernel

theorem sin_pi_over_5_bracket_exact :
    let s : Int := 100000000
    let dLo : Int := 5 * s - 223606798
    let dHi : Int := 5 * s - 223606797
    (58778525 : Int) * 58778525 * 8 < dLo * s ∧
    dHi * s < (58778526 : Int) * 58778526 * 8 :=
  by decide +kernel

theorem sharp_gtz_chain_exact :
    -- 1/6 < 9/50 < 20610737/10^8 < (1-sin(pi/5))/2 < 1648859/8000000 < 138196601/500000000 < 276393203/10^9
    (1 : Int) * 50 < 9 * 6 ∧
    (9 : Int) * 100000000 < 20610737 * 50 ∧
    (20610737 : Int) * 8000000 < 1648859 * 100000000 ∧
    (1648859 : Int) * 500000000 < 138196601 * 8000000 ∧
    (138196601 : Int) * 1000000000 < 276393203 * 500000000 ∧
    -- Sharp lift over 1/6 strictly > 23.6644% (11832211/50000000)
    (20610737 * 6 - 100000000) * 50000000 = 11832211 * 100000000 ∧
    -- Icosahedral ETF lift over 1/6 strictly > 65.8359% (164589803/250000000)
    (138196601 * 6 - 500000000) * 250000000 = 164589803 * 500000000 :=
  by decide +kernel

theorem paired_hollow_det_witness :
    det4 intRing.toOps 0 3 2 (-7) 3 0 11 13 2 11 0 5 (-7) 13 5 0 = 12364 := rfl

/-! ### Witness A3: Exact rational FWHT 8x4 & Pythagorean 4x2 hollow involutions -/
-- FWHT 8x4 in the (even-parity {0,3,5,6}, odd-parity {1,2,4,7}) basis:
-- K8_even = 0, K8_odd = 0, cross block H4 is an exact 4x4 Hadamard matrix with H4 * H4^T = 4 I_4.
inductive Idx4 where
  | i0 | i1 | i2 | i3

def idx4Diag4 (i j : Idx4) : Int :=
  match i with
  | .i0 => match j with | .i0 => 4 | .i1 => 0 | .i2 => 0 | .i3 => 0
  | .i1 => match j with | .i0 => 0 | .i1 => 4 | .i2 => 0 | .i3 => 0
  | .i2 => match j with | .i0 => 0 | .i1 => 0 | .i2 => 4 | .i3 => 0
  | .i3 => match j with | .i0 => 0 | .i1 => 0 | .i2 => 0 | .i3 => 4

def fwhtCross (i j : Idx4) : Int :=
  match i with
  | .i0 => match j with | .i0 => 1 | .i1 => 1 | .i2 => 1 | .i3 => -1
  | .i1 => match j with | .i0 => 1 | .i1 => 1 | .i2 => -1 | .i3 => 1
  | .i2 => match j with | .i0 => 1 | .i1 => -1 | .i2 => 1 | .i3 => 1
  | .i3 => match j with | .i0 => -1 | .i1 => 1 | .i2 => 1 | .i3 => 1

theorem fwht8_even_odd_cross_hadamard (i j : Idx4) :
    fwhtCross i .i0 * fwhtCross j .i0 + fwhtCross i .i1 * fwhtCross j .i1 +
    fwhtCross i .i2 * fwhtCross j .i2 + fwhtCross i .i3 * fwhtCross j .i3 =
    idx4Diag4 i j := by
  cases i <;> cases j <;> rfl

-- Contiguous block K8[{0,1,2,3}] = [[0,1,1,0],[1,0,0,1],[1,0,0,1],[0,1,1,0]]
-- has exact null eigenvector v = (1, -1, -1, 1) with eigenvalue -2 (sigma_min^2 = 0).
theorem fwht8_contiguous_block_singular :
    (0 * 1 + 1 * (-1) + 1 * (-1) + 0 * 1 : Int) = -2 * 1 ∧
    (1 * 1 + 0 * (-1) + 0 * (-1) + 1 * 1 : Int) = -2 * (-1) ∧
    (1 * 1 + 0 * (-1) + 0 * (-1) + 1 * 1 : Int) = -2 * (-1) ∧
    (0 * 1 + 1 * (-1) + 1 * (-1) + 0 * 1 : Int) = -2 * 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

def pythA : Mat2 Int := ⟨0, 3, 3, 0⟩
def pythB : Mat2 Int := ⟨4, 0, 0, -4⟩
def pythD : Mat2 Int := ⟨0, 3, 3, 0⟩

theorem pyth4_hollow_involution :
    pythA.transpose = pythA ∧ pythD.transpose = pythD ∧
    Mat2.add intRing.toOps (Mat2.mul intRing.toOps pythA pythA)
      (Mat2.mul intRing.toOps pythB pythB.transpose) =
      Mat2.smul intRing.toOps 25 (Mat2.identity intRing.toOps) ∧
    Mat2.add intRing.toOps (Mat2.mul intRing.toOps pythA pythB)
      (Mat2.mul intRing.toOps pythB pythD) =
      Mat2.diag intRing.toOps 0 0 ∧
    det2 intRing.toOps pythA = -9 ∧ det2 intRing.toOps pythD = -9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Witness B1: Exact n=2 non-commuting Bethe blowup over Z[sqrt(3)] -/
def z3 (a b : Int) : ZSqrt3 := ⟨a, b⟩

def projP4 : Mat2 ZSqrt3 := ⟨z3 4 0, z3 0 0, z3 0 0, z3 0 0⟩
def projR4 : Mat2 ZSqrt3 := ⟨z3 3 0, z3 0 1, z3 0 1, z3 1 0⟩

theorem proj_P4_R4_identities :
    Mat2.mul sqrt3Ring.toOps projP4 projP4 = Mat2.smul sqrt3Ring.toOps (z3 4 0) projP4 ∧
    Mat2.mul sqrt3Ring.toOps projR4 projR4 = Mat2.smul sqrt3Ring.toOps (z3 4 0) projR4 ∧
    det2 sqrt3Ring.toOps projP4 = z3 0 0 ∧
    det2 sqrt3Ring.toOps projR4 = z3 0 0 ∧
    let diff := Mat2.sub sqrt3Ring.toOps projR4 projP4
    Mat2.mul sqrt3Ring.toOps diff diff = Mat2.smul sqrt3Ring.toOps (z3 4 0) (Mat2.identity sqrt3Ring.toOps) ∧
    Mat2.commutator sqrt3Ring.toOps projP4 projR4 = ⟨z3 0 0, z3 0 4, z3 0 (-4), z3 0 0⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Parametric scaled family A1(d) = (d-1) P4 + 4 I, A2(d) = (d-1) R4 + 4 I (denominator 4 d)
def blowupA1 (d : Int) : Mat2 ZSqrt3 :=
  Mat2.add sqrt3Ring.toOps
    (Mat2.smul sqrt3Ring.toOps (z3 (d - 1) 0) projP4)
    (Mat2.smul sqrt3Ring.toOps (z3 4 0) (Mat2.identity sqrt3Ring.toOps))

def blowupA2 (d : Int) : Mat2 ZSqrt3 :=
  Mat2.add sqrt3Ring.toOps
    (Mat2.smul sqrt3Ring.toOps (z3 (d - 1) 0) projR4)
    (Mat2.smul sqrt3Ring.toOps (z3 4 0) (Mat2.identity sqrt3Ring.toOps))

def blowupA1_E : Mat2 (Ext Polynomial.E (1 + 1 + 1) 0) :=
  let extOps : Ops (Ext Polynomial.E (1 + 1 + 1) 0) :=
    ⟨⟨0, 0⟩, ⟨1, 0⟩, Ext.plus ops (1 + 1 + 1) 0, Ext.minus ops (1 + 1 + 1) 0, Ext.times ops (1 + 1 + 1) 0⟩
  let e4 : Polynomial.E := 1 + 1 + 1 + 1
  let eP4 : Mat2 (Ext Polynomial.E (1 + 1 + 1) 0) := ⟨⟨e4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  Mat2.add extOps
    (Mat2.smul extOps ⟨v 0 - 1, 0⟩ eP4)
    (Mat2.smul extOps ⟨e4, 0⟩ (Mat2.identity extOps))

def blowupA2_E : Mat2 (Ext Polynomial.E (1 + 1 + 1) 0) :=
  let extOps : Ops (Ext Polynomial.E (1 + 1 + 1) 0) :=
    ⟨⟨0, 0⟩, ⟨1, 0⟩, Ext.plus ops (1 + 1 + 1) 0, Ext.minus ops (1 + 1 + 1) 0, Ext.times ops (1 + 1 + 1) 0⟩
  let e3 : Polynomial.E := 1 + 1 + 1
  let e4 : Polynomial.E := 1 + 1 + 1 + 1
  let eR4 : Mat2 (Ext Polynomial.E (1 + 1 + 1) 0) := ⟨⟨e3, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩
  Mat2.add extOps
    (Mat2.smul extOps ⟨v 0 - 1, 0⟩ eR4)
    (Mat2.smul extOps ⟨e4, 0⟩ (Mat2.identity extOps))

theorem blowup_mixedDisc2_parametric (d : Int) :
    mixedDisc2 sqrt3Ring.toOps (blowupA1 d) (blowupA2 d) =
    z3 (4 * (d * d + 6 * d + 1)) 0 := by
  let extOps : Ops (Ext Polynomial.E (1 + 1 + 1) 0) :=
    ⟨⟨0, 0⟩, ⟨1, 0⟩, Ext.plus ops (1 + 1 + 1) 0, Ext.minus ops (1 + 1 + 1) 0, Ext.times ops (1 + 1 + 1) 0⟩
  let mdE := mixedDisc2 extOps blowupA1_E blowupA2_E
  let e4 : Polynomial.E := 1 + 1 + 1 + 1
  let e6 : Polynomial.E := 1 + 1 + 1 + 1 + 1 + 1
  apply Ext.ext
  · exact check intRing [d] mdE.a (e4 * (v 0 * v 0 + e6 * v 0 + 1)) (by decide +kernel)
  · exact check intRing [d] mdE.b 0 (by decide +kernel)

private theorem nat_add_assoc_pure (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

private theorem nat_lt_add_succ (a m : Nat) : a < a + (m + 1) := by
  induction m with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih

-- Universal unbounded blowup for ALL positive integers n = k + 1 >= 1:
-- With d = 4*n^2, D2 = (16*n^4 + 24*n^2 + 1)/(64*n^4) and 2*exp(M) = 1/n,
-- so D2 / (2*exp(M)) = (16*n^4 + 24*n^2 + 1)/(64*n^3) > n / 4 strictly for every n >= 1.
theorem blowup_ratio_exceeds_quarter_n (k : Nat) :
    let n := k + 1
    n * (64 * n * n * n) < (16 * n * n * n * n + 24 * n * n + 1) * 4 := by
  intro n
  have h1 : (16 * n * n * n * n + 24 * n * n + 1) * 4 =
      (16 * n * n * n * n) * 4 + ((24 * n * n * 4 + 3) + 1) := by
    rw [Difference.rd, Difference.rd, nat_add_assoc_pure]
  have h2 : n * (64 * n * n * n) = (16 * n * n * n * n) * 4 := by
    rw [Nat.mul_comm n (64 * n * n * n)]
    rw [Nat.mul_comm (16 * n * n * n * n) 4]
    rw [← Difference.assoc, ← Difference.assoc, ← Difference.assoc, ← Difference.assoc]
  rw [h1, h2]
  exact nat_lt_add_succ ((16 * n * n * n * n) * 4) (24 * n * n * 4 + 3)

theorem blowup_headline_k8 :
    mixedDisc2 sqrt3Ring.toOps (blowupA1 256) (blowupA2 256) = z3 (4 * 67073) 0 ∧
    (67073 : Int) - 32768 = 34305 ∧
    (34305 : Int) > 0 ∧
    (67073 : Int) > 2 * 32768 ∧
    -- Integer congruence scaling on T2 = [[2,1],[1,2]] (invertible over Q, det = 3, det^2 = 9)
    let T2 : Mat2 ZSqrt3 := ⟨z3 2 0, z3 1 0, z3 1 0, z3 2 0⟩
    det2 sqrt3Ring.toOps T2 = z3 3 0 ∧
    mixedDisc2 sqrt3Ring.toOps
      (Mat2.congr sqrt3Ring.toOps T2 (blowupA1 256))
      (Mat2.congr sqrt3Ring.toOps T2 (blowupA2 256)) =
    z3 (9 * 4 * 67073) 0 :=
  ⟨rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-! ### Witness B2: Exact n=3 non-commuting Householder (1,1,1) rational PSD triple (den = 18) -/
def hhB1 : Mat3 Int := ⟨10, -2, -2,  -2, 4, 4,  -2, 4, 4⟩
def hhB2 : Mat3 Int := ⟨4, -2, 4,  -2, 10, -2,  4, -2, 4⟩
def hhB3 : Mat3 Int := ⟨4, 4, -2,  4, 4, -2,  -2, -2, 10⟩

theorem householder_doubly_stochastic :
    hhB1.transpose = hhB1 ∧ hhB2.transpose = hhB2 ∧ hhB3.transpose = hhB3 ∧
    Mat3.trace intRing.toOps hhB1 = 18 ∧
    Mat3.trace intRing.toOps hhB2 = 18 ∧
    Mat3.trace intRing.toOps hhB3 = 18 ∧
    Mat3.add intRing.toOps (Mat3.add intRing.toOps hhB1 hhB2) hhB3 =
      Mat3.smul intRing.toOps 18 (Mat3.identity intRing.toOps) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem householder_psd_minors :
    -- All principal minors >= 0 certify PSD for symmetric 3x3 matrices B1, B2, B3
    (hhB1.a ≥ 0 ∧ hhB1.e ≥ 0 ∧ hhB1.i ≥ 0 ∧
     hhB1.a * hhB1.e - hhB1.b * hhB1.d ≥ 0 ∧
     hhB1.a * hhB1.i - hhB1.c * hhB1.g ≥ 0 ∧
     hhB1.e * hhB1.i - hhB1.f * hhB1.h ≥ 0 ∧
     det3 intRing.toOps hhB1 ≥ 0) ∧
    (hhB2.a ≥ 0 ∧ hhB2.e ≥ 0 ∧ hhB2.i ≥ 0 ∧
     hhB2.a * hhB2.e - hhB2.b * hhB2.d ≥ 0 ∧
     hhB2.a * hhB2.i - hhB2.c * hhB2.g ≥ 0 ∧
     hhB2.e * hhB2.i - hhB2.f * hhB2.h ≥ 0 ∧
     det3 intRing.toOps hhB2 ≥ 0) ∧
    (hhB3.a ≥ 0 ∧ hhB3.e ≥ 0 ∧ hhB3.i ≥ 0 ∧
     hhB3.a * hhB3.e - hhB3.b * hhB3.d ≥ 0 ∧
     hhB3.a * hhB3.i - hhB3.c * hhB3.g ≥ 0 ∧
     hhB3.e * hhB3.i - hhB3.f * hhB3.h ≥ 0 ∧
     det3 intRing.toOps hhB3 ≥ 0) :=
  by decide +kernel

theorem householder_noncommuting :
    Mat3.frobSq intRing.toOps (Mat3.commutator intRing.toOps hhB1 hhB2) = 7776 ∧
    Mat3.frobSq intRing.toOps (Mat3.commutator intRing.toOps hhB1 hhB3) = 7776 ∧
    Mat3.frobSq intRing.toOps (Mat3.commutator intRing.toOps hhB2 hhB3) = 7776 :=
  ⟨rfl, rfl, rfl⟩

theorem householder_variance_and_hierarchy :
    deviation intRing.toOps 18 hhB1 hhB2 hhB3 = 216 ∧
    var3 intRing.toOps hhB1 + var3 intRing.toOps hhB2 + var3 intRing.toOps hhB3 = 432 ∧
    (216 : Int) + 432 = 2 * 18 * 18 ∧
    mixedDisc3 intRing.toOps hhB1 hhB2 hhB3 = 1944 ∧
    mixedDisc3 intRing.toOps (Mat3.pinch intRing.toOps hhB1)
      (Mat3.pinch intRing.toOps hhB2) (Mat3.pinch intRing.toOps hhB3) = 1608 ∧
    -- Strict hierarchy: 2/9 = 1296/5832 < D3(diag) = 1608/5832 < D3 = 1944/5832 = 1/3
    (1296 : Int) < 1608 ∧ (1608 : Int) < 1944 ∧
    -- Quantitative Bapat-Gurvits stability: D3 * (1 - V/50) = 74/225 > 2/9 (666 > 450)
    (1 : Int) * (50 * 3 - 2) * 225 = 74 * (3 * 50 * 3) ∧
    (74 : Int) * 9 > 2 * 225 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem householder_gl3_congruence_and_bridges :
    let T3 : Mat3 Int := ⟨1, 1, 0,  0, 2, 1,  0, 0, 1⟩
    det3 intRing.toOps T3 = 2 ∧
    mixedDisc3 intRing.toOps
      (Mat3.congr intRing.toOps T3 hhB1)
      (Mat3.congr intRing.toOps T3 hhB2)
      (Mat3.congr intRing.toOps T3 hhB3) = 7776 ∧
    let St : Mat3 Int := ⟨3, 1, -2,  1, 5, 2,  -2, 2, 4⟩
    mixedDisc3 intRing.toOps (Mat3.identity intRing.toOps) (Mat3.identity intRing.toOps) St = 24 ∧
    mixedDisc3 intRing.toOps (Mat3.identity intRing.toOps) St St = 76 ∧
    mixedDisc3 intRing.toOps St St St = 96 ∧
    mixedDisc3 intRing.toOps
      (Mat3.diag intRing.toOps 2 3 5)
      (Mat3.diag intRing.toOps 7 11 13)
      (Mat3.diag intRing.toOps 17 19 23) = 3746 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end Witnesses
end HollowMixedDisc
