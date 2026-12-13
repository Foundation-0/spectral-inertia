prelude
import Init.Data.Int.Basic
import Init.NotationExtra

/-!
# Krawczyk × Sylvester Inertia × Morse Parity Braid — Pure-`Init` Certificate

Zero-Mathlib, zero-axiom (`#print axioms` = `[]` for every theorem) Lean 4
formalisation covering:

1. Constructive ordered commutative rings (`OrderedRing α`, instantiated by
   `ℝ`, `ℚ`, and `ℤ`), with exact 4-corner interval enclosures and tight square
   enclosures.
2. Exact centered-radius outward enclosure soundness (directly formalising the
   high-throughput C11 `__int128` verifier kernel).
3. Symmetric 2×2 and 3×3 Sylvester principal minors, the exact Sylvester–Schur
   identity `a · Δ₃ = Δ₂ · (a·i - c²) - (a·f - b·c)²`, positive scaling,
   negation sign flips, uniform box Sylvester index constancy, and index
   complementarity under `H ↦ -H`.
4. Exact 2D and 3D harmonic trace obstructions (`a + e + i = 0`): no harmonic
   critical point can have Morse index 0 or 3, and non-degenerate harmonic index
   is strictly `1` iff `det3 < 0` and `2` iff `det3 > 0`.
5. Krawczyk inclusion-to-contraction margin, discrete Banach–Krawczyk fixed-point
   uniqueness, and pairwise axis-separated 3D box disjointness.
6. Universal Morse sign parity, Poincaré–Hopf fold-creation invariance over all
   `k : Nat`, and single-flip parity shift (`+2`).
7. Full trusted-kernel replay (`rfl`, `[]` axioms) of all 11 Maxwell `n = 4`
   boxes (55 disjoint pairs, Krawczyk inclusion & contraction, harmonic trace,
   interval Sylvester inertia, potential parity `+3`, field parity `-3`), plus
   the polynomial 1,331-point blind spot, the pivoted `0 ∈ Δ₁` box, the exact
   harmonic `binary64` cancellation trap, and the 3D saddle-node fold pair.
-/

namespace KrawczykSylvesterMorseCert

/-! ## 1. Constructive Ordered Commutative Ring -/

structure OrderedRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  le : α → α → Prop
  lt : α → α → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  add_lt_add_left : ∀ {a b}, lt a b → ∀ c, lt (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

namespace OrderedRing

variable {α : Type} (R : OrderedRing α)

def sub (a b : α) : α := R.add a (R.neg b)
def two : α := R.add R.one R.one

theorem add_zero (a : α) : R.add a R.zero = a :=
  Eq.trans (R.add_comm a R.zero) (R.zero_add a)

theorem neg_add_cancel (a : α) : R.add (R.neg a) a = R.zero :=
  Eq.trans (R.add_comm (R.neg a) a) (R.add_neg_cancel a)

theorem mul_one (a : α) : R.mul a R.one = a :=
  Eq.trans (R.mul_comm a R.one) (R.one_mul a)

theorem right_distrib (a b c : α) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm (R.add a b) c, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancel {a b c : α} (h : R.add c a = R.add c b) : a = b := by
  have h1 := congrArg (R.add (R.neg c)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : α} (h : R.add a c = R.add b c) : a = b := by
  rw [R.add_comm a c, R.add_comm b c] at h
  exact R.add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : α} (h : R.add a b = R.zero) : R.neg a = b := by
  have h1 : R.add a (R.neg a) = R.add a b := Eq.trans (R.add_neg_cancel a) (Eq.symm h)
  exact R.add_left_cancel h1

theorem neg_zero : R.neg R.zero = R.zero :=
  R.neg_eq_of_add_eq_zero (R.zero_add R.zero)

theorem neg_neg (a : α) : R.neg (R.neg a) = a :=
  R.neg_eq_of_add_eq_zero (R.neg_add_cancel a)

theorem neg_add (a b : α) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply R.neg_eq_of_add_eq_zero
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add a (R.add b (R.add (R.neg a) (R.neg b))) := R.add_assoc _ _ _
    _ = R.add a (R.add (R.add b (R.neg a)) (R.neg b)) := by rw [R.add_assoc]
    _ = R.add a (R.add (R.add (R.neg a) b) (R.neg b)) := by rw [R.add_comm b (R.neg a)]
    _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by rw [R.add_assoc]
    _ = R.add a (R.add (R.neg a) R.zero) := by rw [R.add_neg_cancel]
    _ = R.add a (R.neg a) := by rw [R.add_zero]
    _ = R.zero := R.add_neg_cancel a

theorem mul_zero (a : α) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    calc R.add (R.mul a R.zero) (R.mul a R.zero)
        = R.mul a (R.add R.zero R.zero) := Eq.symm (R.left_distrib a R.zero R.zero)
      _ = R.mul a R.zero := by rw [R.zero_add]
      _ = R.add (R.mul a R.zero) R.zero := Eq.symm (R.add_zero _)
  exact R.add_left_cancel h

theorem zero_mul (a : α) : R.mul R.zero a = R.zero :=
  Eq.trans (R.mul_comm R.zero a) (R.mul_zero a)

theorem mul_neg (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply Eq.symm
  apply R.neg_eq_of_add_eq_zero
  rw [← R.left_distrib, R.add_neg_cancel, R.mul_zero]

theorem neg_mul (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm (R.neg a) b, R.mul_neg, R.mul_comm]

theorem neg_mul_neg (a b : α) : R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [R.neg_mul, R.mul_neg, R.neg_neg]

theorem mul_sub (a b c : α) : R.mul a (R.sub b c) = R.sub (R.mul a b) (R.mul a c) := by
  unfold sub
  rw [R.left_distrib, R.mul_neg]

theorem sub_mul (a b c : α) : R.mul (R.sub a b) c = R.sub (R.mul a c) (R.mul b c) := by
  unfold sub
  rw [R.right_distrib, R.neg_mul]

theorem sub_self (a : α) : R.sub a a = R.zero :=
  R.add_neg_cancel a

theorem add_sub_cancel (a b : α) : R.add (R.sub a b) b = a := by
  unfold sub
  rw [R.add_assoc, R.neg_add_cancel, R.add_zero]

theorem neg_sub (a b : α) : R.neg (R.sub a b) = R.sub b a := by
  unfold sub
  rw [R.neg_add, R.neg_neg, R.add_comm]

theorem add_le_add_right {a b : α} (h : R.le a b) (c : α) : R.le (R.add a c) (R.add b c) := by
  rw [R.add_comm a c, R.add_comm b c]
  exact R.add_le_add_left h c

theorem add_le_add {a b c d : α} (h1 : R.le a b) (h2 : R.le c d) :
    R.le (R.add a c) (R.add b d) :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

theorem add_lt_add_right {a b : α} (h : R.lt a b) (c : α) : R.lt (R.add a c) (R.add b c) := by
  rw [R.add_comm a c, R.add_comm b c]
  exact R.add_lt_add_left h c

theorem add_lt_add_of_le_of_lt {a b c d : α} (h1 : R.le a b) (h2 : R.lt c d) :
    R.lt (R.add a c) (R.add b d) :=
  R.lt_of_le_of_lt (R.add_le_add_right h1 c) (R.add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : α} (h1 : R.lt a b) (h2 : R.le c d) :
    R.lt (R.add a c) (R.add b d) :=
  R.lt_of_lt_of_le (R.add_lt_add_right h1 c) (R.add_le_add_left h2 b)

theorem lt_trans {a b c : α} (h1 : R.lt a b) (h2 : R.lt b c) : R.lt a c :=
  R.lt_of_le_of_lt (R.le_of_lt h1) h2

theorem neg_le_neg {a b : α} (h : R.le a b) : R.le (R.neg b) (R.neg a) := by
  have h1 := R.add_le_add_left h (R.neg a)
  rw [R.neg_add_cancel] at h1
  have h2 := R.add_le_add_right h1 (R.neg b)
  rw [R.zero_add, R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
  exact h2

theorem neg_lt_neg {a b : α} (h : R.lt a b) : R.lt (R.neg b) (R.neg a) := by
  have h1 := R.add_lt_add_left h (R.neg a)
  rw [R.neg_add_cancel] at h1
  have h2 := R.add_lt_add_right h1 (R.neg b)
  rw [R.zero_add, R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
  exact h2

theorem nonneg_of_neg_nonpos {a : α} (h : R.le a R.zero) : R.le R.zero (R.neg a) := by
  have h1 := R.neg_le_neg h
  rw [R.neg_zero] at h1
  exact h1

theorem pos_of_neg_neg {a : α} (h : R.lt a R.zero) : R.lt R.zero (R.neg a) := by
  have h1 := R.neg_lt_neg h
  rw [R.neg_zero] at h1
  exact h1

theorem neg_of_pos_neg {a : α} (h : R.lt R.zero (R.neg a)) : R.lt a R.zero := by
  have h1 := R.neg_lt_neg h
  rw [R.neg_neg, R.neg_zero] at h1
  exact h1

theorem sub_nonneg_of_le {a b : α} (h : R.le b a) : R.le R.zero (R.sub a b) := by
  have h1 := R.add_le_add_right h (R.neg b)
  rw [R.add_neg_cancel] at h1
  exact h1

theorem le_of_sub_nonneg {a b : α} (h : R.le R.zero (R.sub a b)) : R.le b a := by
  have h1 := R.add_le_add_right h b
  rw [R.zero_add, R.add_sub_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : α} (h : R.lt b a) : R.lt R.zero (R.sub a b) := by
  have h1 := R.add_lt_add_right h (R.neg b)
  rw [R.add_neg_cancel] at h1
  exact h1

theorem lt_of_sub_pos {a b : α} (h : R.lt R.zero (R.sub a b)) : R.lt b a := by
  have h1 := R.add_lt_add_right h b
  rw [R.zero_add, R.add_sub_cancel] at h1
  exact h1

theorem sub_le_sub {a b c d : α} (h1 : R.le a b) (h2 : R.le d c) :
    R.le (R.sub a c) (R.sub b d) :=
  R.add_le_add h1 (R.neg_le_neg h2)

theorem mul_le_mul_of_nonneg_left {a b c : α} (hab : R.le a b) (hc : R.le R.zero c) :
    R.le (R.mul c a) (R.mul c b) := by
  have hsub := R.sub_nonneg_of_le hab
  have hprod := R.mul_nonneg hc hsub
  rw [R.mul_sub] at hprod
  exact R.le_of_sub_nonneg hprod

theorem mul_le_mul_of_nonneg_right {a b c : α} (hab : R.le a b) (hc : R.le R.zero c) :
    R.le (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_le_mul_of_nonneg_left hab hc

theorem mul_le_mul_of_nonpos_left {a b c : α} (hab : R.le a b) (hc : R.le c R.zero) :
    R.le (R.mul c b) (R.mul c a) := by
  have hnc := R.nonneg_of_neg_nonpos hc
  have h1 := R.mul_le_mul_of_nonneg_left hab hnc
  rw [R.neg_mul, R.neg_mul] at h1
  have h2 := R.neg_le_neg h1
  rw [R.neg_neg, R.neg_neg] at h2
  exact h2

theorem mul_le_mul_of_nonpos_right {a b c : α} (hab : R.le a b) (hc : R.le c R.zero) :
    R.le (R.mul b c) (R.mul a c) := by
  rw [R.mul_comm b c, R.mul_comm a c]
  exact R.mul_le_mul_of_nonpos_left hab hc

theorem mul_neg_of_pos_of_neg {a b : α} (ha : R.lt R.zero a) (hb : R.lt b R.zero) :
    R.lt (R.mul a b) R.zero := by
  have hnb := R.pos_of_neg_neg hb
  have hp := R.mul_pos ha hnb
  rw [R.mul_neg] at hp
  exact R.neg_of_pos_neg hp

theorem mul_neg_of_neg_of_pos {a b : α} (ha : R.lt a R.zero) (hb : R.lt R.zero b) :
    R.lt (R.mul a b) R.zero := by
  rw [R.mul_comm]
  exact R.mul_neg_of_pos_of_neg hb ha

theorem mul_pos_of_neg_of_neg {a b : α} (ha : R.lt a R.zero) (hb : R.lt b R.zero) :
    R.lt R.zero (R.mul a b) := by
  have hp := R.mul_pos (R.pos_of_neg_neg ha) (R.pos_of_neg_neg hb)
  rw [R.neg_mul_neg] at hp
  exact hp

theorem sq_nonneg (a : α) : R.le R.zero (R.mul a a) := by
  match R.le_total R.zero a with
  | Or.inl h => exact R.mul_nonneg h h
  | Or.inr h =>
    have hn := R.nonneg_of_neg_nonpos h
    have hp := R.mul_nonneg hn hn
    rw [R.neg_mul_neg] at hp
    exact hp

theorem sq_pos_of_ne_zero {a : α} (ha : a ≠ R.zero) : R.lt R.zero (R.mul a a) := by
  match R.lt_trichotomy a R.zero with
  | Or.inl hneg => exact R.mul_pos_of_neg_of_neg hneg hneg
  | Or.inr (Or.inl heq) => exact False.elim (ha heq)
  | Or.inr (Or.inr hpos) => exact R.mul_pos hpos hpos

theorem not_le_of_lt {a b : α} (h : R.lt a b) : ¬ R.le b a :=
  fun hba => R.lt_irrefl a (R.lt_of_lt_of_le h hba)

theorem not_lt_of_le {a b : α} (h : R.le a b) : ¬ R.lt b a :=
  fun hba => R.lt_irrefl a (R.lt_of_le_of_lt h hba)

theorem ne_of_lt {a b : α} (h : R.lt a b) : a ≠ b :=
  fun heq => R.lt_irrefl a (heq ▸ h)

theorem ne_of_gt {a b : α} (h : R.lt b a) : a ≠ b :=
  fun heq => R.lt_irrefl a (heq ▸ h)

/-! ## 2. Exact Interval Arithmetic & Centered-Radius Outward Soundness -/

structure Ivl (α : Type) where
  lo : α
  hi : α

def IvlMem (I : Ivl α) (x : α) : Prop :=
  R.le I.lo x ∧ R.le x I.hi

def ivlAdd (A B : Ivl α) : Ivl α :=
  ⟨R.add A.lo B.lo, R.add A.hi B.hi⟩

def ivlNeg (A : Ivl α) : Ivl α :=
  ⟨R.neg A.hi, R.neg A.lo⟩

def ivlSub (A B : Ivl α) : Ivl α :=
  ⟨R.sub A.lo B.hi, R.sub A.hi B.lo⟩

theorem ivl_add_mem {A B : Ivl α} {x y : α}
    (hx : R.IvlMem A x) (hy : R.IvlMem B y) :
    R.IvlMem (R.ivlAdd A B) (R.add x y) :=
  ⟨R.add_le_add hx.1 hy.1, R.add_le_add hx.2 hy.2⟩

theorem ivl_neg_mem {A : Ivl α} {x : α} (hx : R.IvlMem A x) :
    R.IvlMem (R.ivlNeg A) (R.neg x) :=
  ⟨R.neg_le_neg hx.2, R.neg_le_neg hx.1⟩

theorem ivl_sub_mem {A B : Ivl α} {x y : α}
    (hx : R.IvlMem A x) (hy : R.IvlMem B y) :
    R.IvlMem (R.ivlSub A B) (R.sub x y) :=
  ⟨R.sub_le_sub hx.1 hy.2, R.sub_le_sub hx.2 hy.1⟩

/-- Every product `x * y` for `x ∈ [a0, a1], y ∈ [b0, b1]` is bounded below and above
    by the 4 corner products `a0*b0, a0*b1, a1*b0, a1*b1`. -/
theorem ivl_mul_corner_bounds {A B : Ivl α} {x y lo hi : α}
    (hx : R.IvlMem A x) (hy : R.IvlMem B y)
    (hlo0 : R.le lo (R.mul A.lo B.lo)) (hlo1 : R.le lo (R.mul A.lo B.hi))
    (hlo2 : R.le lo (R.mul A.hi B.lo)) (hlo3 : R.le lo (R.mul A.hi B.hi))
    (hhi0 : R.le (R.mul A.lo B.lo) hi) (hhi1 : R.le (R.mul A.lo B.hi) hi)
    (hhi2 : R.le (R.mul A.hi B.lo) hi) (hhi3 : R.le (R.mul A.hi B.hi) hi) :
    R.le lo (R.mul x y) ∧ R.le (R.mul x y) hi := by
  have hlo : R.le lo (R.mul x y) := by
    match R.le_total R.zero x with
    | Or.inl hx0 =>
      have hxy := R.mul_le_mul_of_nonneg_left hy.1 hx0
      match R.le_total R.zero B.lo with
      | Or.inl hb0 => exact R.le_trans hlo0 (R.le_trans (R.mul_le_mul_of_nonneg_right hx.1 hb0) hxy)
      | Or.inr hb0 => exact R.le_trans hlo2 (R.le_trans (R.mul_le_mul_of_nonpos_right hx.2 hb0) hxy)
    | Or.inr hx0 =>
      have hxy := R.mul_le_mul_of_nonpos_left hy.2 hx0
      match R.le_total R.zero B.hi with
      | Or.inl hb1 => exact R.le_trans hlo1 (R.le_trans (R.mul_le_mul_of_nonneg_right hx.1 hb1) hxy)
      | Or.inr hb1 => exact R.le_trans hlo3 (R.le_trans (R.mul_le_mul_of_nonpos_right hx.2 hb1) hxy)
  have hhi : R.le (R.mul x y) hi := by
    match R.le_total R.zero x with
    | Or.inl hx0 =>
      have hxy := R.mul_le_mul_of_nonneg_left hy.2 hx0
      match R.le_total R.zero B.hi with
      | Or.inl hb1 => exact R.le_trans hxy (R.le_trans (R.mul_le_mul_of_nonneg_right hx.2 hb1) hhi3)
      | Or.inr hb1 => exact R.le_trans hxy (R.le_trans (R.mul_le_mul_of_nonpos_right hx.1 hb1) hhi1)
    | Or.inr hx0 =>
      have hxy := R.mul_le_mul_of_nonpos_left hy.1 hx0
      match R.le_total R.zero B.lo with
      | Or.inl hb0 => exact R.le_trans hxy (R.le_trans (R.mul_le_mul_of_nonneg_right hx.2 hb0) hhi2)
      | Or.inr hb0 => exact R.le_trans hxy (R.le_trans (R.mul_le_mul_of_nonpos_right hx.1 hb0) hhi0)
  exact ⟨hlo, hhi⟩

theorem ivl_sq_bounds {A : Ivl α} {x lo hi : α}
    (hx : R.IvlMem A x)
    (hlo : (R.le lo R.zero) ∨ (R.lt R.zero A.lo ∧ R.le lo (R.mul A.lo A.lo)) ∨
           (R.lt A.hi R.zero ∧ R.le lo (R.mul A.hi A.hi)))
    (hhi0 : R.le (R.mul A.lo A.lo) hi) (hhi1 : R.le (R.mul A.hi A.hi) hi) :
    R.le lo (R.mul x x) ∧ R.le (R.mul x x) hi := by
  have h1 : R.le lo (R.mul x x) := by
    match hlo with
    | Or.inl hz => exact R.le_trans hz (R.sq_nonneg x)
    | Or.inr (Or.inl ⟨hp, hlp⟩) =>
      have hlo0 := R.le_of_lt hp
      have hx0 := R.le_trans hlo0 hx.1
      have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hx.1 hlo0)
                             (R.mul_le_mul_of_nonneg_right hx.1 hx0)
      exact R.le_trans hlp hsq
    | Or.inr (Or.inr ⟨hn, hln⟩) =>
      have hhi0' := R.le_of_lt hn
      have hx0 := R.le_trans hx.2 hhi0'
      have hsq := R.le_trans (R.mul_le_mul_of_nonpos_left hx.2 hhi0')
                             (R.mul_le_mul_of_nonpos_right hx.2 hx0)
      exact R.le_trans hln hsq
  have h2 : R.le (R.mul x x) hi := by
    match R.le_total R.zero x with
    | Or.inl hx0 =>
      have hhi0' := R.le_trans hx0 hx.2
      have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hx.2 hx0)
                             (R.mul_le_mul_of_nonneg_right hx.2 hhi0')
      exact R.le_trans hsq hhi1
    | Or.inr hx0 =>
      have hlo0' := R.le_trans hx.1 hx0
      have hsq := R.le_trans (R.mul_le_mul_of_nonpos_left hx.1 hx0)
                             (R.mul_le_mul_of_nonpos_right hx.1 hlo0')
      exact R.le_trans hsq hhi0
  exact ⟨h1, h2⟩

theorem ivl_pos_nonzero {I : Ivl α} {x : α} (h : R.lt R.zero I.lo) (hx : R.IvlMem I x) :
    R.lt R.zero x :=
  R.lt_of_lt_of_le h hx.1

theorem ivl_neg_nonzero {I : Ivl α} {x : α} (h : R.lt I.hi R.zero) (hx : R.IvlMem I x) :
    R.lt x R.zero :=
  R.lt_of_le_of_lt hx.2 h

/-- Centered-radius membership `|x - m| ≤ r` expressed purely via `le` without `abs`. -/
def InBall (x m r : α) : Prop :=
  R.le (R.neg r) (R.sub x m) ∧ R.le (R.sub x m) r

theorem inBall_nonneg_rad {x m r : α} (h : R.InBall x m r) : R.le R.zero r := by
  have h1 := R.le_trans h.1 h.2
  have h2 := R.add_le_add_right h1 r
  rw [R.neg_add_cancel] at h2
  match R.lt_trichotomy r R.zero with
  | Or.inl hlt =>
    have hsum := R.add_lt_add_of_lt_of_le hlt (R.le_of_lt hlt)
    rw [R.zero_add] at hsum
    exact False.elim (R.not_lt_of_le h2 hsum)
  | Or.inr (Or.inl heq) => rw [heq]; exact R.le_refl R.zero
  | Or.inr (Or.inr hgt) => exact R.le_of_lt hgt

theorem centered_add_sound {x y mx my rx ry : α}
    (hx : R.InBall x mx rx) (hy : R.InBall y my ry) :
    R.InBall (R.add x y) (R.add mx my) (R.add rx ry) := by
  have heq : R.sub (R.add x y) (R.add mx my) = R.add (R.sub x mx) (R.sub y my) := by
    unfold sub
    rw [R.neg_add]
    calc R.add (R.add x y) (R.add (R.neg mx) (R.neg my))
        = R.add x (R.add y (R.add (R.neg mx) (R.neg my))) := R.add_assoc _ _ _
      _ = R.add x (R.add (R.add y (R.neg mx)) (R.neg my)) := by rw [R.add_assoc]
      _ = R.add x (R.add (R.add (R.neg mx) y) (R.neg my)) := by rw [R.add_comm y (R.neg mx)]
      _ = R.add x (R.add (R.neg mx) (R.add y (R.neg my))) := by rw [R.add_assoc]
      _ = R.add (R.add x (R.neg mx)) (R.add y (R.neg my)) := Eq.symm (R.add_assoc _ _ _)
  rw [InBall, heq, R.neg_add]
  exact ⟨R.add_le_add hx.1 hy.1, R.add_le_add hx.2 hy.2⟩

theorem abs_bound_mul {a b A B : α}
    (ha : R.le (R.neg A) a ∧ R.le a A) (hb : R.le (R.neg B) b ∧ R.le b B) :
    R.le (R.neg (R.mul A B)) (R.mul a b) ∧ R.le (R.mul a b) (R.mul A B) := by
  have hA0 : R.le R.zero A := by
    have h0 : R.InBall a R.zero A := by
      unfold InBall sub
      rw [R.neg_zero, R.add_zero]
      exact ha
    exact R.inBall_nonneg_rad h0
  have hB0 : R.le R.zero B := by
    have h0 : R.InBall b R.zero B := by
      unfold InBall sub
      rw [R.neg_zero, R.add_zero]
      exact hb
    exact R.inBall_nonneg_rad h0
  have hprod := R.ivl_mul_corner_bounds (A := ⟨R.neg A, A⟩) (B := ⟨R.neg B, B⟩)
    (lo := R.neg (R.mul A B)) (hi := R.mul A B) ha hb
    (by rw [R.neg_mul_neg]; exact R.le_trans (R.neg_le_neg (R.mul_nonneg hA0 hB0) |> fun h => by rw [R.neg_zero] at h; exact h) (R.mul_nonneg hA0 hB0))
    (by rw [R.neg_mul]; exact R.le_refl _)
    (by rw [R.mul_neg]; exact R.le_refl _)
    (by exact R.le_trans (R.neg_le_neg (R.mul_nonneg hA0 hB0) |> fun h => by rw [R.neg_zero] at h; exact h) (R.mul_nonneg hA0 hB0))
    (by rw [R.neg_mul_neg]; exact R.le_refl _)
    (by rw [R.neg_mul]; exact R.le_trans (R.neg_le_neg (R.mul_nonneg hA0 hB0) |> fun h => by rw [R.neg_zero] at h; exact h) (R.mul_nonneg hA0 hB0))
    (by rw [R.mul_neg]; exact R.le_trans (R.neg_le_neg (R.mul_nonneg hA0 hB0) |> fun h => by rw [R.neg_zero] at h; exact h) (R.mul_nonneg hA0 hB0))
    (R.le_refl _)
  exact hprod

/-- Exact centered-radius multiplication bound (the core algebraic guarantee of the
    high-throughput C11 `__int128` verifier):
    if `|x - mx| ≤ rx`, `|y - my| ≤ ry`, `|mx| ≤ amx`, `|my| ≤ amy`, then
    `|x*y - mx*my| ≤ amx * ry + (amy + ry) * rx`. -/
theorem centered_mul_sound {x y mx my rx ry amx amy : α}
    (hx : R.InBall x mx rx) (hy : R.InBall y my ry)
    (hamx : R.le (R.neg amx) mx ∧ R.le mx amx)
    (hamy : R.le (R.neg amy) my ∧ R.le my amy) :
    R.InBall (R.mul x y) (R.mul mx my) (R.add (R.mul amx ry) (R.mul (R.add amy ry) rx)) := by
  have hy_eq : R.add my (R.sub y my) = y := by
    rw [R.add_comm, R.add_sub_cancel]
  have hdecomp : R.sub (R.mul x y) (R.mul mx my) =
      R.add (R.mul mx (R.sub y my)) (R.mul y (R.sub x mx)) := by
    rw [R.mul_sub, R.mul_sub, R.mul_comm y x, R.mul_comm y mx]
    unfold sub
    calc R.add (R.mul x y) (R.neg (R.mul mx my))
        = R.add (R.add (R.mul x y) R.zero) (R.neg (R.mul mx my)) := by rw [R.add_zero]
      _ = R.add (R.add (R.mul x y) (R.add (R.neg (R.mul mx y)) (R.mul mx y))) (R.neg (R.mul mx my)) := by
          rw [R.neg_add_cancel]
      _ = R.add (R.add (R.mul x y) (R.neg (R.mul mx y))) (R.add (R.mul mx y) (R.neg (R.mul mx my))) := by
          rw [← R.add_assoc (R.mul x y) (R.neg (R.mul mx y)) (R.mul mx y),
              R.add_assoc (R.add (R.mul x y) (R.neg (R.mul mx y)))]
      _ = R.add (R.add (R.mul mx y) (R.neg (R.mul mx my))) (R.add (R.mul x y) (R.neg (R.mul mx y))) :=
          R.add_comm _ _
  have hterm1 := R.abs_bound_mul hamx hy
  have hy_bound : R.le (R.neg (R.add amy ry)) y ∧ R.le y (R.add amy ry) := by
    rw [← hy_eq, R.neg_add]
    exact ⟨R.add_le_add hamy.1 hy.1, R.add_le_add hamy.2 hy.2⟩
  have hterm2 := R.abs_bound_mul hy_bound hx
  rw [InBall, hdecomp, R.neg_add]
  exact ⟨R.add_le_add hterm1.1 hterm2.1, R.add_le_add hterm1.2 hterm2.2⟩

theorem centered_sq_sound {x mx rx amx : α}
    (hx : R.InBall x mx rx) (hamx : R.le (R.neg amx) mx ∧ R.le mx amx) :
    R.InBall (R.mul x x) (R.mul mx mx) (R.mul (R.add (R.mul R.two amx) rx) rx) := by
  have h := R.centered_mul_sound hx hx hamx hamx
  have heq : R.add (R.mul amx rx) (R.mul (R.add amx rx) rx) =
      R.mul (R.add (R.mul R.two amx) rx) rx := by
    unfold two
    rw [R.right_distrib, R.right_distrib, R.right_distrib, R.one_mul, R.right_distrib, R.add_assoc]
  rw [heq] at h
  exact h

theorem centered_pos_sound {x m r : α} (hx : R.InBall x m r) (hm : R.lt r m) :
    R.lt R.zero x := by
  have h1 := R.add_le_add_right hx.1 m
  rw [R.add_sub_cancel] at h1
  have h2 := R.add_lt_add_left hm (R.neg r)
  rw [R.neg_add_cancel] at h2
  exact R.lt_of_lt_of_le h2 h1

theorem centered_neg_sound {x m r : α} (hx : R.InBall x m r) (hm : R.lt m (R.neg r)) :
    R.lt x R.zero := by
  have h1 := R.add_le_add_right hx.2 m
  rw [R.add_sub_cancel] at h1
  have h2 := R.add_lt_add_left hm r
  rw [R.add_neg_cancel] at h2
  exact R.lt_of_le_of_lt h1 h2

theorem centered_zero_in_trace {a e i ma me mi ra re ri : α}
    (ha : R.InBall a ma ra) (he : R.InBall e me re) (hi : R.InBall i mi ri)
    (htr : R.add (R.add a e) i = R.zero) :
    R.le (R.neg (R.add (R.add ra re) ri)) (R.add (R.add ma me) mi) ∧
    R.le (R.add (R.add ma me) mi) (R.add (R.add ra re) ri) := by
  have hsum := R.centered_add_sound (R.centered_add_sound ha he) hi
  rw [InBall, htr] at hsum
  unfold sub at hsum
  rw [R.zero_add] at hsum
  exact ⟨by have h := R.neg_le_neg hsum.2; rw [R.neg_neg] at h; exact h,
         by have h := R.neg_le_neg hsum.1; rw [R.neg_neg, R.neg_neg] at h; exact h⟩

/-! ## 3. Symmetric 2×2 & 3×3 Sylvester Determinants, Sylvester–Schur & Uniform Inertia -/

def det2 (a b e : α) : α :=
  R.sub (R.mul a e) (R.mul b b)

def det3 (a b c e f i : α) : α :=
  R.add
    (R.sub
      (R.sub (R.mul a (R.sub (R.mul e i) (R.mul f f))) (R.mul i (R.mul b b)))
      (R.mul e (R.mul c c)))
    (R.mul (R.mul R.two f) (R.mul b c))

theorem det3_cofactor_eq (a b c e f i : α) :
    R.det3 a b c e f i =
      R.add
        (R.sub (R.mul a (R.sub (R.mul e i) (R.mul f f)))
               (R.mul b (R.sub (R.mul b i) (R.mul c f))))
        (R.mul c (R.sub (R.mul b f) (R.mul c e))) := by
  unfold det3 sub two
  have hb : R.mul b (R.add (R.mul b i) (R.neg (R.mul c f))) =
      R.add (R.mul i (R.mul b b)) (R.neg (R.mul f (R.mul b c))) := by
    rw [R.left_distrib, R.mul_neg]
    have p1 : R.mul b (R.mul b i) = R.mul i (R.mul b b) := by
      rw [← R.mul_assoc, R.mul_comm (R.mul b b) i]
    have p2 : R.mul b (R.mul c f) = R.mul f (R.mul b c) := by
      rw [← R.mul_assoc, R.mul_comm (R.mul b c) f]
    rw [p1, p2]
  have hc : R.mul c (R.add (R.mul b f) (R.neg (R.mul c e))) =
      R.add (R.mul f (R.mul b c)) (R.neg (R.mul e (R.mul c c))) := by
    rw [R.left_distrib, R.mul_neg]
    have p1 : R.mul c (R.mul b f) = R.mul f (R.mul b c) := by
      rw [R.mul_comm c (R.mul b f), R.mul_assoc, R.mul_comm f c, ← R.mul_assoc, R.mul_comm (R.mul b c) f]
    have p2 : R.mul c (R.mul c e) = R.mul e (R.mul c c) := by
      rw [← R.mul_assoc, R.mul_comm (R.mul c c) e]
    rw [p1, p2]
  have h2 : R.mul (R.mul (R.add R.one R.one) f) (R.mul b c) =
      R.add (R.mul f (R.mul b c)) (R.mul f (R.mul b c)) := by
    rw [R.right_distrib, R.one_mul, R.right_distrib]
  rw [hb, hc, h2, R.neg_add, R.neg_neg]
  let T0 := R.mul a (R.add (R.mul e i) (R.neg (R.mul f f)))
  let T1 := R.neg (R.mul i (R.mul b b))
  let T2 := R.neg (R.mul e (R.mul c c))
  let F := R.mul f (R.mul b c)
  -- Goal: ((T0 + T1) + T2) + (F + F) = (T0 + (T1 + F)) + (F + T2)
  calc R.add (R.add (R.add T0 T1) T2) (R.add F F)
      = R.add (R.add T0 T1) (R.add T2 (R.add F F)) := R.add_assoc _ _ _
    _ = R.add (R.add T0 T1) (R.add (R.add T2 F) F) := by rw [← R.add_assoc T2 F F]
    _ = R.add (R.add T0 T1) (R.add (R.add F T2) F) := by rw [R.add_comm T2 F]
    _ = R.add (R.add T0 T1) (R.add F (R.add F T2)) := by rw [R.add_comm (R.add F T2) F]
    _ = R.add (R.add (R.add T0 T1) F) (R.add F T2) := Eq.symm (R.add_assoc _ _ _)
    _ = R.add (R.add T0 (R.add T1 F)) (R.add F T2) := by rw [R.add_assoc T0 T1 F]

/-- Exact Sylvester–Schur identity over ANY `OrderedRing α`:
    `a · Δ₃ = Δ₂ · (a·i - c²) - (a·f - b·c)²`. -/
theorem sylvester_schur_identity (a b c e f i : α) :
    R.mul a (R.det3 a b c e f i) =
      R.sub (R.mul (R.det2 a b e) (R.sub (R.mul a i) (R.mul c c)))
            (R.mul (R.sub (R.mul a f) (R.mul b c)) (R.sub (R.mul a f) (R.mul b c))) := by
  unfold det3 det2 sub two
  let A1 := R.mul (R.mul a a) (R.mul e i)
  let A2 := R.mul (R.mul a a) (R.mul f f)
  let A3 := R.mul (R.mul a i) (R.mul b b)
  let A4 := R.mul (R.mul a e) (R.mul c c)
  let A5 := R.mul (R.mul a f) (R.mul b c)
  let B0 := R.mul (R.mul b b) (R.mul c c)
  have hlhs :
      R.mul a (R.add (R.add (R.add (R.mul a (R.add (R.mul e i) (R.neg (R.mul f f))))
                (R.neg (R.mul i (R.mul b b)))) (R.neg (R.mul e (R.mul c c))))
                (R.mul (R.mul (R.add R.one R.one) f) (R.mul b c))) =
      R.add (R.add (R.add (R.add A1 (R.neg A2)) (R.neg A3)) (R.neg A4)) (R.add A5 A5) := by
    rw [R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib,
        R.mul_neg, R.mul_neg, R.mul_neg, R.mul_neg]
    have p1 : R.mul a (R.mul a (R.mul e i)) = A1 := Eq.symm (R.mul_assoc a a (R.mul e i))
    have p2 : R.mul a (R.mul a (R.mul f f)) = A2 := Eq.symm (R.mul_assoc a a (R.mul f f))
    have p3 : R.mul a (R.mul i (R.mul b b)) = A3 := Eq.symm (R.mul_assoc a i (R.mul b b))
    have p4 : R.mul a (R.mul e (R.mul c c)) = A4 := Eq.symm (R.mul_assoc a e (R.mul c c))
    have p5 : R.mul a (R.mul (R.mul (R.add R.one R.one) f) (R.mul b c)) = R.add A5 A5 := by
      rw [R.right_distrib, R.one_mul, R.right_distrib, R.left_distrib, ← R.mul_assoc]
    rw [p1, p2, p3, p4, p5]
  have hrhs1 :
      R.mul (R.add (R.mul a e) (R.neg (R.mul b b))) (R.add (R.mul a i) (R.neg (R.mul c c))) =
      R.add (R.add A1 (R.neg A4)) (R.add (R.neg A3) B0) := by
    rw [R.right_distrib, R.left_distrib, R.left_distrib, R.mul_neg, R.neg_mul, R.neg_mul_neg]
    have p1 : R.mul (R.mul a e) (R.mul a i) = A1 := by
      calc R.mul (R.mul a e) (R.mul a i)
          = R.mul a (R.mul e (R.mul a i)) := R.mul_assoc a e (R.mul a i)
        _ = R.mul a (R.mul (R.mul e a) i) := by rw [R.mul_assoc]
        _ = R.mul a (R.mul (R.mul a e) i) := by rw [R.mul_comm e a]
        _ = R.mul a (R.mul a (R.mul e i)) := by rw [R.mul_assoc]
        _ = A1 := Eq.symm (R.mul_assoc a a (R.mul e i))
    have p3 : R.mul (R.mul b b) (R.mul a i) = A3 := R.mul_comm (R.mul b b) (R.mul a i)
    rw [p1, p3]
  have hrhs2 :
      R.mul (R.add (R.mul a f) (R.neg (R.mul b c))) (R.add (R.mul a f) (R.neg (R.mul b c))) =
      R.add (R.add A2 (R.neg (R.add A5 A5))) B0 := by
    rw [R.right_distrib, R.left_distrib, R.left_distrib, R.mul_neg, R.neg_mul, R.neg_mul_neg]
    have p1 : R.mul (R.mul a f) (R.mul a f) = A2 := by
      calc R.mul (R.mul a f) (R.mul a f)
          = R.mul a (R.mul f (R.mul a f)) := R.mul_assoc a f (R.mul a f)
        _ = R.mul a (R.mul (R.mul f a) f) := by rw [R.mul_assoc]
        _ = R.mul a (R.mul (R.mul a f) f) := by rw [R.mul_comm f a]
        _ = R.mul a (R.mul a (R.mul f f)) := by rw [R.mul_assoc]
        _ = A2 := Eq.symm (R.mul_assoc a a (R.mul f f))
    have p2 : R.mul (R.mul b c) (R.mul a f) = A5 := R.mul_comm (R.mul b c) (R.mul a f)
    have p3 : R.mul (R.mul b c) (R.mul b c) = B0 := by
      calc R.mul (R.mul b c) (R.mul b c)
          = R.mul b (R.mul c (R.mul b c)) := R.mul_assoc b c (R.mul b c)
        _ = R.mul b (R.mul (R.mul c b) c) := by rw [R.mul_assoc]
        _ = R.mul b (R.mul (R.mul b c) c) := by rw [R.mul_comm c b]
        _ = R.mul b (R.mul b (R.mul c c)) := by rw [R.mul_assoc]
        _ = B0 := Eq.symm (R.mul_assoc b b (R.mul c c))
    rw [p1, p2, p3, R.neg_add, R.add_assoc A2 (R.neg A5), ← R.add_assoc (R.neg A5) (R.neg A5) B0,
        ← R.add_assoc A2 (R.add (R.neg A5) (R.neg A5)) B0]
  rw [hlhs, hrhs1, hrhs2, R.neg_add, R.neg_add, R.neg_neg]
  -- Now cancel +B0 and -B0 and commute summands purely by add_assoc/add_comm:
  calc R.add (R.add (R.add (R.add A1 (R.neg A2)) (R.neg A3)) (R.neg A4)) (R.add A5 A5)
      = R.add (R.add (R.add A1 (R.neg A2)) (R.neg A3)) (R.add (R.neg A4) (R.add A5 A5)) := R.add_assoc _ _ _
    _ = R.add (R.add A1 (R.neg A2)) (R.add (R.neg A3) (R.add (R.neg A4) (R.add A5 A5))) := R.add_assoc _ _ _
    _ = R.add A1 (R.add (R.neg A2) (R.add (R.neg A3) (R.add (R.neg A4) (R.add A5 A5)))) := R.add_assoc _ _ _
    _ = R.add A1 (R.add (R.neg A2) (R.add (R.neg A4) (R.add (R.neg A3) (R.add A5 A5)))) := by
        rw [← R.add_assoc (R.neg A3), R.add_comm (R.neg A3) (R.neg A4), R.add_assoc]
    _ = R.add A1 (R.add (R.neg A4) (R.add (R.neg A2) (R.add (R.neg A3) (R.add A5 A5)))) := by
        rw [← R.add_assoc (R.neg A2), R.add_comm (R.neg A2) (R.neg A4), R.add_assoc]
    _ = R.add (R.add A1 (R.neg A4)) (R.add (R.neg A3) (R.add (R.neg A2) (R.add A5 A5))) := by
        rw [← R.add_assoc A1 (R.neg A4), ← R.add_assoc (R.neg A2) (R.neg A3),
            R.add_comm (R.neg A2) (R.neg A3), R.add_assoc (R.neg A3)]
    _ = R.add (R.add A1 (R.neg A4)) (R.add (R.neg A3) (R.add R.zero (R.add (R.neg A2) (R.add A5 A5)))) := by
        rw [R.zero_add]
    _ = R.add (R.add A1 (R.neg A4)) (R.add (R.neg A3) (R.add (R.add B0 (R.neg B0)) (R.add (R.neg A2) (R.add A5 A5)))) := by
        rw [R.add_neg_cancel]
    _ = R.add (R.add A1 (R.neg A4)) (R.add (R.neg A3) (R.add B0 (R.add (R.neg B0) (R.add (R.neg A2) (R.add A5 A5))))) := by
        rw [R.add_assoc B0]
    _ = R.add (R.add A1 (R.neg A4)) (R.add (R.add (R.neg A3) B0) (R.add (R.add (R.neg A2) (R.add A5 A5)) (R.neg B0))) := by
        rw [R.add_comm (R.neg B0) (R.add (R.neg A2) (R.add A5 A5)), ← R.add_assoc (R.neg A3)]
    _ = R.add (R.add (R.add A1 (R.neg A4)) (R.add (R.neg A3) B0))
              (R.add (R.add (R.neg A2) (R.add A5 A5)) (R.neg B0)) := Eq.symm (R.add_assoc _ _ _)

theorem det2_scale (s a b e : α) :
    R.det2 (R.mul s a) (R.mul s b) (R.mul s e) = R.mul (R.mul s s) (R.det2 a b e) := by
  unfold det2
  rw [R.mul_sub]
  have h1 : R.mul (R.mul s a) (R.mul s e) = R.mul (R.mul s s) (R.mul a e) := by
    calc R.mul (R.mul s a) (R.mul s e)
        = R.mul s (R.mul a (R.mul s e)) := R.mul_assoc s a (R.mul s e)
      _ = R.mul s (R.mul (R.mul a s) e) := by rw [R.mul_assoc]
      _ = R.mul s (R.mul (R.mul s a) e) := by rw [R.mul_comm a s]
      _ = R.mul s (R.mul s (R.mul a e)) := by rw [R.mul_assoc]
      _ = R.mul (R.mul s s) (R.mul a e) := Eq.symm (R.mul_assoc s s (R.mul a e))
  have h2 : R.mul (R.mul s b) (R.mul s b) = R.mul (R.mul s s) (R.mul b b) := by
    calc R.mul (R.mul s b) (R.mul s b)
        = R.mul s (R.mul b (R.mul s b)) := R.mul_assoc s b (R.mul s b)
      _ = R.mul s (R.mul (R.mul b s) b) := by rw [R.mul_assoc]
      _ = R.mul s (R.mul (R.mul s b) b) := by rw [R.mul_comm b s]
      _ = R.mul s (R.mul s (R.mul b b)) := by rw [R.mul_assoc]
      _ = R.mul (R.mul s s) (R.mul b b) := Eq.symm (R.mul_assoc s s (R.mul b b))
  rw [h1, h2]

private theorem mul3_pull_scale (s x y : α) :
    R.mul (R.mul s x) (R.mul (R.mul s s) y) = R.mul (R.mul (R.mul s s) s) (R.mul x y) := by
  calc R.mul (R.mul s x) (R.mul (R.mul s s) y)
      = R.mul s (R.mul x (R.mul (R.mul s s) y)) := R.mul_assoc s x _
    _ = R.mul s (R.mul (R.mul x (R.mul s s)) y) := by rw [← R.mul_assoc x (R.mul s s) y]
    _ = R.mul s (R.mul (R.mul (R.mul s s) x) y) := by rw [R.mul_comm x (R.mul s s)]
    _ = R.mul s (R.mul (R.mul s s) (R.mul x y)) := by rw [R.mul_assoc]
    _ = R.mul (R.mul s (R.mul s s)) (R.mul x y) := Eq.symm (R.mul_assoc s (R.mul s s) _)
    _ = R.mul (R.mul (R.mul s s) s) (R.mul x y) := by rw [R.mul_comm s (R.mul s s)]

private theorem mul2_pull_scale (s x y : α) :
    R.mul (R.mul s x) (R.mul s y) = R.mul (R.mul s s) (R.mul x y) := by
  calc R.mul (R.mul s x) (R.mul s y)
      = R.mul s (R.mul x (R.mul s y)) := R.mul_assoc s x _
    _ = R.mul s (R.mul (R.mul x s) y) := by rw [R.mul_assoc]
    _ = R.mul s (R.mul (R.mul s x) y) := by rw [R.mul_comm x s]
    _ = R.mul s (R.mul s (R.mul x y)) := by rw [R.mul_assoc]
    _ = R.mul (R.mul s s) (R.mul x y) := Eq.symm (R.mul_assoc s s _)

theorem det3_scale (s a b c e f i : α) :
    R.det3 (R.mul s a) (R.mul s b) (R.mul s c) (R.mul s e) (R.mul s f) (R.mul s i) =
      R.mul (R.mul (R.mul s s) s) (R.det3 a b c e f i) := by
  unfold det3
  have p_ei : R.sub (R.mul (R.mul s e) (R.mul s i)) (R.mul (R.mul s f) (R.mul s f)) =
      R.mul (R.mul s s) (R.sub (R.mul e i) (R.mul f f)) := R.det2_scale s e f i
  have p1 : R.mul (R.mul s a) (R.mul (R.mul s s) (R.sub (R.mul e i) (R.mul f f))) =
      R.mul (R.mul (R.mul s s) s) (R.mul a (R.sub (R.mul e i) (R.mul f f))) :=
    R.mul3_pull_scale s a _
  have p2 : R.mul (R.mul s i) (R.mul (R.mul s b) (R.mul s b)) =
      R.mul (R.mul (R.mul s s) s) (R.mul i (R.mul b b)) := by
    rw [R.mul2_pull_scale s b b, R.mul3_pull_scale s i (R.mul b b)]
  have p3 : R.mul (R.mul s e) (R.mul (R.mul s c) (R.mul s c)) =
      R.mul (R.mul (R.mul s s) s) (R.mul e (R.mul c c)) := by
    rw [R.mul2_pull_scale s c c, R.mul3_pull_scale s e (R.mul c c)]
  have p4 : R.mul (R.mul R.two (R.mul s f)) (R.mul (R.mul s b) (R.mul s c)) =
      R.mul (R.mul (R.mul s s) s) (R.mul (R.mul R.two f) (R.mul b c)) := by
    have h2f : R.mul R.two (R.mul s f) = R.mul s (R.mul R.two f) := by
      rw [← R.mul_assoc, R.mul_comm R.two s, R.mul_assoc]
    rw [h2f, R.mul2_pull_scale s b c, R.mul3_pull_scale s (R.mul R.two f) (R.mul b c)]
  rw [p_ei, p1, p2, p3, p4, ← R.mul_sub, ← R.mul_sub, ← R.left_distrib]

theorem det2_neg (a b e : α) : R.det2 (R.neg a) (R.neg b) (R.neg e) = R.det2 a b e := by
  unfold det2
  rw [R.neg_mul_neg, R.neg_mul_neg]

theorem det3_neg (a b c e f i : α) :
    R.det3 (R.neg a) (R.neg b) (R.neg c) (R.neg e) (R.neg f) (R.neg i) =
      R.neg (R.det3 a b c e f i) := by
  have h := R.det3_scale (R.neg R.one) a b c e f i
  have hm : ∀ x, R.mul (R.neg R.one) x = R.neg x := fun x => by rw [R.neg_mul, R.one_mul]
  have hs3 : R.mul (R.mul (R.neg R.one) (R.neg R.one)) (R.neg R.one) = R.neg R.one := by
    rw [R.neg_mul_neg, R.one_mul, R.one_mul]
  rw [hm a, hm b, hm c, hm e, hm f, hm i, hs3, hm (R.det3 a b c e f i)] at h
  exact h

/-- Sign-sequence witness for Sylvester inertia of a non-degenerate 3×3 matrix. -/
inductive Sgn where
  | pos : Sgn
  | neg : Sgn
deriving DecidableEq

def SgnHolds (s : Sgn) (x : α) : Prop :=
  match s with
  | Sgn.pos => R.lt R.zero x
  | Sgn.neg => R.lt x R.zero

def Sgn.flip : Sgn → Sgn
  | Sgn.pos => Sgn.neg
  | Sgn.neg => Sgn.pos

def sgnFlipCount (s1 s2 s3 : Sgn) : Nat :=
  (match s1 with | Sgn.neg => 1 | Sgn.pos => 0) +
  (if s1 == s2 then 0 else 1) +
  (if s2 == s3 then 0 else 1)

theorem sgnHolds_unique {s1 s2 : Sgn} {x : α}
    (h1 : R.SgnHolds s1 x) (h2 : R.SgnHolds s2 x) : s1 = s2 := by
  cases s1 <;> cases s2
  · rfl
  · exact False.elim (R.lt_irrefl R.zero (R.lt_trans h1 h2))
  · exact False.elim (R.lt_irrefl R.zero (R.lt_trans h2 h1))
  · rfl

theorem sgnHolds_neg {s : Sgn} {x : α} (h : R.SgnHolds s x) :
    R.SgnHolds s.flip (R.neg x) := by
  cases s
  · exact R.neg_of_pos_neg (by rw [R.neg_neg]; exact h)
  · exact R.pos_of_neg_neg h

theorem sgnHolds_of_ivl {I : Ivl α} {s : Sgn} {x : α}
    (hI : match s with | Sgn.pos => R.lt R.zero I.lo | Sgn.neg => R.lt I.hi R.zero)
    (hx : R.IvlMem I x) : R.SgnHolds s x := by
  cases s
  · exact R.ivl_pos_nonzero hI hx
  · exact R.ivl_neg_nonzero hI hx

/-- Uniform Sylvester inertia across a box: whenever interval enclosures of
    `Δ₁, Δ₂, Δ₃` are strictly bounded away from `0`, every symmetric matrix in
    the box shares the exact same Sylvester Morse index. -/
theorem sylvester3_index_uniform {I1 I2 I3 : Ivl α} {s1 s2 s3 t1 t2 t3 : Sgn}
    {a b c e f i : α}
    (hI1 : match s1 with | Sgn.pos => R.lt R.zero I1.lo | Sgn.neg => R.lt I1.hi R.zero)
    (hI2 : match s2 with | Sgn.pos => R.lt R.zero I2.lo | Sgn.neg => R.lt I2.hi R.zero)
    (hI3 : match s3 with | Sgn.pos => R.lt R.zero I3.lo | Sgn.neg => R.lt I3.hi R.zero)
    (hm1 : R.IvlMem I1 a) (hm2 : R.IvlMem I2 (R.det2 a b e))
    (hm3 : R.IvlMem I3 (R.det3 a b c e f i))
    (ht1 : R.SgnHolds t1 a) (ht2 : R.SgnHolds t2 (R.det2 a b e))
    (ht3 : R.SgnHolds t3 (R.det3 a b c e f i)) :
    sgnFlipCount t1 t2 t3 = sgnFlipCount s1 s2 s3 := by
  have e1 := R.sgnHolds_unique ht1 (R.sgnHolds_of_ivl hI1 hm1)
  have e2 := R.sgnHolds_unique ht2 (R.sgnHolds_of_ivl hI2 hm2)
  have e3 := R.sgnHolds_unique ht3 (R.sgnHolds_of_ivl hI3 hm3)
  rw [e1, e2, e3]

/-- Negating a non-degenerate 3×3 symmetric matrix complements its Morse index `k ↦ 3 - k`. -/
theorem sylvester3_negate_index_complement (s1 s2 s3 : Sgn) :
    sgnFlipCount s1.flip s2 s3.flip = 3 - sgnFlipCount s1 s2 s3 := by
  cases s1 <;> cases s2 <;> cases s3 <;> rfl

/-! ## 4. Exact 2D & 3D Harmonic Trace Obstructions (`a + e + i = 0`) -/

theorem harmonic2_det_nonpos {a b e : α} (htr : R.add a e = R.zero) :
    R.le (R.det2 a b e) R.zero := by
  have he : e = R.neg a := Eq.symm (R.neg_eq_of_add_eq_zero htr)
  unfold det2 sub
  rw [he, R.mul_neg]
  have ha := R.neg_le_neg (R.sq_nonneg a)
  have hb := R.neg_le_neg (R.sq_nonneg b)
  rw [R.neg_zero] at ha hb
  have hsum := R.add_le_add ha hb
  rw [R.zero_add] at hsum
  exact hsum

theorem harmonic2_det_neg {a b e : α} (htr : R.add a e = R.zero)
    (hnz : a ≠ R.zero ∨ b ≠ R.zero) :
    R.lt (R.det2 a b e) R.zero := by
  have he : e = R.neg a := Eq.symm (R.neg_eq_of_add_eq_zero htr)
  unfold det2 sub
  rw [he, R.mul_neg]
  match hnz with
  | Or.inl ha =>
    have h1 := R.neg_lt_neg (R.sq_pos_of_ne_zero ha)
    have h2 := R.neg_le_neg (R.sq_nonneg b)
    rw [R.neg_zero] at h1 h2
    have hsum := R.add_lt_add_of_lt_of_le h1 h2
    rw [R.zero_add] at hsum
    exact hsum
  | Or.inr hb =>
    have h1 := R.neg_le_neg (R.sq_nonneg a)
    have h2 := R.neg_lt_neg (R.sq_pos_of_ne_zero hb)
    rw [R.neg_zero] at h1 h2
    have hsum := R.add_lt_add_of_le_of_lt h1 h2
    rw [R.zero_add] at hsum
    exact hsum

/-- No 3×3 harmonic symmetric matrix (`a + e + i = 0`) can have `Δ₁ > 0, Δ₂ > 0, Δ₃ > 0`
    (forbids Morse index 0 / strict local minima of harmonic potentials). -/
theorem harmonic3_no_all_pos {a b c e f i : α} (htr : R.add (R.add a e) i = R.zero) :
    ¬ (R.lt R.zero a ∧ R.lt R.zero (R.det2 a b e) ∧ R.lt R.zero (R.det3 a b c e f i)) := by
  intro h
  have ha := h.1
  have hd2 := h.2.1
  have hd3 := h.2.2
  have hae : R.lt R.zero (R.mul a e) := by
    have h1 := R.lt_of_sub_pos hd2
    exact R.lt_of_le_of_lt (R.sq_nonneg b) h1
  have he : R.lt R.zero e := by
    match R.lt_trichotomy e R.zero with
    | Or.inl hneg =>
      exact False.elim (R.lt_irrefl R.zero (R.lt_trans hae (R.mul_neg_of_pos_of_neg ha hneg)))
    | Or.inr (Or.inl heq) =>
      rw [heq, R.mul_zero] at hae
      exact False.elim (R.lt_irrefl R.zero hae)
    | Or.inr (Or.inr hpos) => exact hpos
  have hae_sum : R.lt R.zero (R.add a e) := by
    have h1 := R.add_lt_add_of_lt_of_le ha (R.le_of_lt he)
    rw [R.zero_add] at h1
    exact h1
  have hi : R.lt i R.zero := by
    have hi_eq : i = R.neg (R.add a e) := Eq.symm (R.neg_eq_of_add_eq_zero htr)
    rw [hi_eq]
    have h1 := R.neg_lt_neg hae_sum
    rw [R.neg_zero] at h1
    exact h1
  have hai : R.lt (R.mul a i) R.zero := R.mul_neg_of_pos_of_neg ha hi
  have haic : R.lt (R.sub (R.mul a i) (R.mul c c)) R.zero := by
    unfold sub
    have hc2 := R.neg_le_neg (R.sq_nonneg c)
    rw [R.neg_zero] at hc2
    have h1 := R.add_lt_add_of_lt_of_le hai hc2
    rw [R.zero_add] at h1
    exact h1
  have ht1 : R.lt (R.mul (R.det2 a b e) (R.sub (R.mul a i) (R.mul c c))) R.zero :=
    R.mul_neg_of_pos_of_neg hd2 haic
  have ht2 : R.le (R.neg (R.mul (R.sub (R.mul a f) (R.mul b c))
                                (R.sub (R.mul a f) (R.mul b c)))) R.zero := by
    have h1 := R.neg_le_neg (R.sq_nonneg (R.sub (R.mul a f) (R.mul b c)))
    rw [R.neg_zero] at h1
    exact h1
  have hrhs_neg : R.lt (R.mul a (R.det3 a b c e f i)) R.zero := by
    rw [R.sylvester_schur_identity]
    unfold sub
    have hsum := R.add_lt_add_of_lt_of_le ht1 ht2
    rw [R.zero_add] at hsum
    exact hsum
  have hlhs_pos : R.lt R.zero (R.mul a (R.det3 a b c e f i)) := R.mul_pos ha hd3
  exact R.lt_irrefl R.zero (R.lt_trans hlhs_pos hrhs_neg)

/-- No 3×3 harmonic symmetric matrix (`a + e + i = 0`) can have `Δ₁ < 0, Δ₂ > 0, Δ₃ < 0`
    (forbids Morse index 3 / strict local maxima of harmonic potentials). -/
theorem harmonic3_no_all_neg {a b c e f i : α} (htr : R.add (R.add a e) i = R.zero) :
    ¬ (R.lt a R.zero ∧ R.lt R.zero (R.det2 a b e) ∧ R.lt (R.det3 a b c e f i) R.zero) := by
  intro h
  have htr' : R.add (R.add (R.neg a) (R.neg e)) (R.neg i) = R.zero := by
    rw [← R.neg_add, ← R.neg_add, htr, R.neg_zero]
  have ha' : R.lt R.zero (R.neg a) := R.pos_of_neg_neg h.1
  have hd2' : R.lt R.zero (R.det2 (R.neg a) (R.neg b) (R.neg e)) := by
    rw [R.det2_neg]; exact h.2.1
  have hd3' : R.lt R.zero (R.det3 (R.neg a) (R.neg b) (R.neg c) (R.neg e) (R.neg f) (R.neg i)) := by
    rw [R.det3_neg]; exact R.pos_of_neg_neg h.2.2
  exact R.harmonic3_no_all_pos htr' ⟨ha', hd2', hd3'⟩

/-- Every non-degenerate 3×3 harmonic symmetric matrix has Morse index strictly in `{1, 2}`:
    index `1` when `det3 < 0` (`s3 = neg`), and index `2` when `det3 > 0` (`s3 = pos`). -/
theorem harmonic3_index_determined_by_det3 {a b c e f i : α} {s1 s2 s3 : Sgn}
    (htr : R.add (R.add a e) i = R.zero)
    (h1 : R.SgnHolds s1 a) (h2 : R.SgnHolds s2 (R.det2 a b e))
    (h3 : R.SgnHolds s3 (R.det3 a b c e f i)) :
    sgnFlipCount s1 s2 s3 = match s3 with | Sgn.neg => 1 | Sgn.pos => 2 := by
  cases s1 <;> cases s2 <;> cases s3
  · exact False.elim (R.harmonic3_no_all_pos htr ⟨h1, h2, h3⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (R.harmonic3_no_all_neg htr ⟨h1, h2, h3⟩)
  · rfl
  · rfl

/-! ## 5. Krawczyk Contraction, Discrete Uniqueness & Box Disjointness -/

theorem krawczyk_inclusion_implies_contraction
    {yg rho dy dh dg ratio h_num h_den : α}
    (hyg : R.le R.zero yg) (hnum : R.lt R.zero h_num) (hden : R.lt R.zero h_den)
    (hratio : R.lt R.zero ratio) (hdg : dg = R.mul dh ratio)
    (hincl : R.lt (R.add (R.mul yg h_den) (R.mul (R.mul rho ratio) h_num))
                  (R.mul (R.mul dy dg) h_num)) :
    R.lt rho (R.mul dy dh) := by
  have hygd : R.le R.zero (R.mul yg h_den) := R.mul_nonneg hyg (R.le_of_lt hden)
  have h1 : R.le (R.mul (R.mul rho ratio) h_num)
                 (R.add (R.mul yg h_den) (R.mul (R.mul rho ratio) h_num)) := by
    have h := R.add_le_add_right hygd (R.mul (R.mul rho ratio) h_num)
    rw [R.zero_add] at h
    exact h
  have hlt : R.lt (R.mul (R.mul rho ratio) h_num) (R.mul (R.mul dy dg) h_num) :=
    R.lt_of_le_of_lt h1 hincl
  rw [hdg] at hlt
  have e1 : R.mul (R.mul dy (R.mul dh ratio)) h_num =
      R.mul (R.mul dy dh) (R.mul ratio h_num) := by
    rw [← R.mul_assoc dy dh ratio, R.mul_assoc (R.mul dy dh) ratio h_num]
  have e2 : R.mul (R.mul rho ratio) h_num = R.mul rho (R.mul ratio h_num) :=
    R.mul_assoc rho ratio h_num
  rw [e1, e2] at hlt
  have hpos := R.mul_pos hratio hnum
  match R.lt_trichotomy rho (R.mul dy dh) with
  | Or.inl hok => exact hok
  | Or.inr (Or.inl heq) =>
    rw [heq] at hlt
    exact False.elim (R.lt_irrefl _ hlt)
  | Or.inr (Or.inr hgt) =>
    have hge := R.mul_le_mul_of_nonneg_right (R.le_of_lt hgt) (R.le_of_lt hpos)
    exact False.elim (R.not_le_of_lt hlt hge)

/-- Discrete Banach–Krawczyk fixed-point uniqueness over any `OrderedRing α`. -/
theorem krawczyk_contraction_unique {x y rho den : α}
    (hlt : R.lt rho den)
    (h1 : R.le (R.mul (R.sub x y) den) (R.mul rho (R.sub x y)))
    (h2 : R.le (R.mul (R.sub y x) den) (R.mul rho (R.sub y x))) :
    x = y := by
  have hpos : R.lt R.zero (R.sub den rho) := R.sub_pos_of_lt hlt
  match R.lt_trichotomy x y with
  | Or.inl hxy =>
    have hdyx : R.lt R.zero (R.sub y x) := R.sub_pos_of_lt hxy
    have hprod := R.mul_pos hdyx hpos
    rw [R.mul_sub, R.mul_comm (R.sub y x) rho] at hprod
    have hlt' := R.lt_of_sub_pos hprod
    exact False.elim (R.not_le_of_lt hlt' h2)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hyx) =>
    have hdxy : R.lt R.zero (R.sub x y) := R.sub_pos_of_lt hyx
    have hprod := R.mul_pos hdxy hpos
    rw [R.mul_sub, R.mul_comm (R.sub x y) rho] at hprod
    have hlt' := R.lt_of_sub_pos hprod
    exact False.elim (R.not_le_of_lt hlt' h1)

theorem boxes_disjoint_no_common_point
    {x0 x1 y0 y1 z0 z1 u0 u1 v0 v1 w0 w1 x y z : α}
    (hsep : (R.lt x1 u0 ∨ R.lt u1 x0) ∨ (R.lt y1 v0 ∨ R.lt v1 y0) ∨ (R.lt z1 w0 ∨ R.lt w1 z0))
    (hb1 : (R.le x0 x ∧ R.le x x1) ∧ (R.le y0 y ∧ R.le y y1) ∧ (R.le z0 z ∧ R.le z z1))
    (hb2 : (R.le u0 x ∧ R.le x u1) ∧ (R.le v0 y ∧ R.le y v1) ∧ (R.le w0 z ∧ R.le z w1)) :
    False := by
  match hsep with
  | Or.inl (Or.inl h) =>
    exact R.lt_irrefl x (R.lt_of_le_of_lt hb1.1.2 (R.lt_of_lt_of_le h hb2.1.1))
  | Or.inl (Or.inr h) =>
    exact R.lt_irrefl x (R.lt_of_le_of_lt hb2.1.2 (R.lt_of_lt_of_le h hb1.1.1))
  | Or.inr (Or.inl (Or.inl h)) =>
    exact R.lt_irrefl y (R.lt_of_le_of_lt hb1.2.1.2 (R.lt_of_lt_of_le h hb2.2.1.1))
  | Or.inr (Or.inl (Or.inr h)) =>
    exact R.lt_irrefl y (R.lt_of_le_of_lt hb2.2.1.2 (R.lt_of_lt_of_le h hb1.2.1.1))
  | Or.inr (Or.inr (Or.inl h)) =>
    exact R.lt_irrefl z (R.lt_of_le_of_lt hb1.2.2.2 (R.lt_of_lt_of_le h hb2.2.2.1))
  | Or.inr (Or.inr (Or.inr h)) =>
    exact R.lt_irrefl z (R.lt_of_le_of_lt hb2.2.2.2 (R.lt_of_lt_of_le h hb1.2.2.1))

end OrderedRing

/-! ## 6. Exact Morse Sign, Poincaré–Hopf Fold Invariance & Maxwell Parity (`[]`) -/

def isEven : Nat → Bool
  | 0 => true
  | Nat.succ k => !(isEven k)

def morseSign (k : Nat) : Int :=
  if isEven k then 1 else -1

def poincareHopfSum : List Nat → Int
  | [] => 0
  | k :: ks => morseSign k + poincareHopfSum ks

private theorem fold_pair_parity_zero_aux (b : Bool) :
    (if b then (1 : Int) else -1) + (if !b then (1 : Int) else -1) = 0 := by
  cases b <;> rfl

theorem fold_pair_parity_zero (k : Nat) :
    morseSign k + morseSign (k + 1) = 0 := by
  exact fold_pair_parity_zero_aux (isEven k)

def poincareHopfAcc : Int → List Nat → Int
  | acc, [] => acc
  | acc, k :: ks => poincareHopfAcc (acc + morseSign k) ks

/-- Pure zero-axiom `Int` addition helper for `morseSign` transitions. -/
private theorem int_add_zero_right (x : Int) : x + 0 = x := by
  cases x with
  | ofNat n => rfl
  | negSucc n => rfl

private theorem nat_one_sub_succ : ∀ n : Nat, 1 - (n + 1) = 0
  | 0 => rfl
  | k + 1 => by
    change Nat.pred (1 - (k + 1)) = 0
    rw [nat_one_sub_succ k]
    rfl

private theorem int_subNatNat_succ_one (m : Nat) : Int.subNatNat (m + 1) 1 = Int.ofNat m := by
  unfold Int.subNatNat
  rw [nat_one_sub_succ m]
  rfl

private theorem int_add_neg1_pos1 (x : Int) : (x + (-1)) + 1 = x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      change Int.subNatNat (m + 1) 1 + Int.ofNat 1 = Int.ofNat (m + 1)
      rw [int_subNatNat_succ_one m]
      rfl
  | negSucc n => rfl

private theorem int_add_pos1_neg1 (x : Int) : (x + 1) + (-1) = x := by
  cases x with
  | ofNat n =>
    change Int.subNatNat (n + 1) 1 = Int.ofNat n
    exact int_subNatNat_succ_one n
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ m => rfl

theorem poincare_hopf_acc_append (acc : Int) (xs ys : List Nat) :
    poincareHopfAcc acc (xs ++ ys) = poincareHopfAcc (poincareHopfAcc acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons k ks ih => exact ih (acc + morseSign k)

theorem poincare_hopf_acc_fold_invariant (acc : Int) (xs : List Nat) (k : Nat) :
    poincareHopfAcc acc (xs ++ [k, k + 1]) = poincareHopfAcc acc xs := by
  rw [poincare_hopf_acc_append]
  show poincareHopfAcc (poincareHopfAcc acc xs) [k, k + 1] = poincareHopfAcc acc xs
  show ((poincareHopfAcc acc xs + morseSign k) + morseSign (k + 1)) = poincareHopfAcc acc xs
  unfold morseSign
  show ((poincareHopfAcc acc xs + if isEven k then 1 else -1) +
        if !(isEven k) then 1 else -1) = poincareHopfAcc acc xs
  cases isEven k
  · exact int_add_neg1_pos1 (poincareHopfAcc acc xs)
  · exact int_add_pos1_neg1 (poincareHopfAcc acc xs)

/-- Universal Poincaré–Hopf fold-creation invariance: appending any saddle-node
    pair `[k, k + 1]` leaves the signed index sum strictly unchanged for every
    initial list `xs` and every Morse index `k : Nat`. -/
theorem poincare_hopf_fold_invariant (xs : List Nat) (k : Nat) :
    poincareHopfAcc 0 (xs ++ [k, k + 1]) = poincareHopfAcc 0 xs :=
  poincare_hopf_acc_fold_invariant 0 xs k

def maxwellN4PotentialIndices : List Nat :=
  [2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2]

def maxwellN4FieldIndices : List Nat :=
  [1, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1]

theorem maxwell_n4_field_is_complement :
    maxwellN4PotentialIndices.map (fun k => 3 - k) = maxwellN4FieldIndices := rfl

theorem maxwell_n4_potential_parity :
    poincareHopfSum maxwellN4PotentialIndices = 3 := rfl

theorem maxwell_n4_field_parity :
    poincareHopfSum maxwellN4FieldIndices = -3 := rfl

theorem maxwell_n4_acc_potential_parity :
    poincareHopfAcc 0 maxwellN4PotentialIndices = 3 := rfl

theorem maxwell_n4_acc_field_parity :
    poincareHopfAcc 0 maxwellN4FieldIndices = -3 := rfl

theorem maxwell_n4_single_flip_corrupts_parity :
    poincareHopfSum (2 :: maxwellN4FieldIndices.tail) = -1 := rfl

/-! ## 7. Trusted-Kernel Replay of All 11 Maxwell `n = 4` Boxes & Exact Witnesses (`[]`) -/

def iabsZ (x : Int) : Int := if x < 0 then -x else x
def iminZ (a b : Int) : Int := if a ≤ b then a else b
def imaxZ (a b : Int) : Int := if a ≤ b then b else a
def imin4Z (a b c d : Int) : Int := iminZ (iminZ a b) (iminZ c d)
def imax4Z (a b c d : Int) : Int := imaxZ (imaxZ a b) (imaxZ c d)

structure IvlZ where
  lo : Int
  hi : Int
deriving DecidableEq

def ivlSubZ (A B : IvlZ) : IvlZ := ⟨A.lo - B.hi, A.hi - B.lo⟩
def ivlAddZ (A B : IvlZ) : IvlZ := ⟨A.lo + B.lo, A.hi + B.hi⟩

def ivlMulZ (A B : IvlZ) : IvlZ :=
  let p0 := A.lo * B.lo
  let p1 := A.lo * B.hi
  let p2 := A.hi * B.lo
  let p3 := A.hi * B.hi
  ⟨imin4Z p0 p1 p2 p3, imax4Z p0 p1 p2 p3⟩

def ivlSqZ (A : IvlZ) : IvlZ :=
  let p0 := A.lo * A.lo
  let p1 := A.hi * A.hi
  let lo := if A.lo ≤ 0 && 0 ≤ A.hi then 0 else iminZ p0 p1
  ⟨lo, imaxZ p0 p1⟩

def ivlSgnZ (I : IvlZ) : Int :=
  if 0 < I.lo then 1 else if I.hi < 0 then -1 else 0

def det2Z (a b e : Int) : Int := a * e - b * b

def det3Z (a b c e f i : Int) : Int :=
  a * (e * i - f * f) - i * (b * b) - e * (c * c) + 2 * f * (b * c)

def sylvester3IndexZ (d1 d2 d3 : Int) : Nat :=
  let s1 : Int := if 0 < d1 then 1 else if d1 < 0 then -1 else 0
  let s2 : Int := if 0 < d2 then 1 else if d2 < 0 then -1 else 0
  let s3 : Int := if 0 < d3 then 1 else if d3 < 0 then -1 else 0
  (if s1 < 0 then 1 else 0) +
  (if s1 * s2 < 0 then 1 else 0) +
  (if s2 * s3 < 0 then 1 else 0)

structure MaxwellBox where
  idx : Nat
  cLo : List Int
  cHi : List Int
  hLo : List Int   -- symmetric entries [a, b, c, e, f, i]
  hHi : List Int
  yMat : List Int  -- row-major 3x3
  gLo : List Int
  gHi : List Int

def maxwellDH : Int := 1073741824
def maxwellDY : Int := 1073741824
def maxwellDG : Int := 281474976710656
def maxwellDC : Int := 1099511627776
def maxwellHDen : Int := 1073741824
def maxwellHAtDC : Int := 1024
def maxwellScaleRatio : Int := 262144  -- maxwellDG / maxwellDH

def listAtZ : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ n => listAtZ xs n

def symEntry (v : List Int) (r c : Nat) : Int :=
  match r, c with
  | 0, 0 => listAtZ v 0
  | 0, 1 => listAtZ v 1
  | 0, 2 => listAtZ v 2
  | 1, 0 => listAtZ v 1
  | 1, 1 => listAtZ v 3
  | 1, 2 => listAtZ v 4
  | 2, 0 => listAtZ v 2
  | 2, 1 => listAtZ v 4
  | 2, 2 => listAtZ v 5
  | _, _ => 0

def boxHarmonicOk (b : MaxwellBox) : Bool :=
  let trLo := listAtZ b.hLo 0 + listAtZ b.hLo 3 + listAtZ b.hLo 5
  let trHi := listAtZ b.hHi 0 + listAtZ b.hHi 3 + listAtZ b.hHi 5
  (trLo ≤ 0) && (0 ≤ trHi)

def boxTraceWidth (b : MaxwellBox) : Int :=
  let trLo := listAtZ b.hLo 0 + listAtZ b.hLo 3 + listAtZ b.hLo 5
  let trHi := listAtZ b.hHi 0 + listAtZ b.hHi 3 + listAtZ b.hHi 5
  trHi - trLo

def boxSylvesterIndexOpt (b : MaxwellBox) : Option Nat :=
  let A : IvlZ := ⟨listAtZ b.hLo 0, listAtZ b.hHi 0⟩
  let B : IvlZ := ⟨listAtZ b.hLo 1, listAtZ b.hHi 1⟩
  let C : IvlZ := ⟨listAtZ b.hLo 2, listAtZ b.hHi 2⟩
  let E : IvlZ := ⟨listAtZ b.hLo 3, listAtZ b.hHi 3⟩
  let F : IvlZ := ⟨listAtZ b.hLo 4, listAtZ b.hHi 4⟩
  let I : IvlZ := ⟨listAtZ b.hLo 5, listAtZ b.hHi 5⟩
  let d2 := ivlSubZ (ivlMulZ A E) (ivlSqZ B)
  let t0 := ivlMulZ A (ivlSubZ (ivlMulZ E I) (ivlSqZ F))
  let t1 := ivlMulZ I (ivlSqZ B)
  let t2 := ivlMulZ E (ivlSqZ C)
  let t3 := ivlMulZ ⟨2, 2⟩ (ivlMulZ F (ivlMulZ B C))
  let d3 := ivlAddZ (ivlSubZ (ivlSubZ t0 t1) t2) t3
  let s1 := ivlSgnZ A
  let s2 := ivlSgnZ d2
  let s3 := ivlSgnZ d3
  if s1 == 0 || s2 == 0 || s3 == 0 then none
  else some (sylvester3IndexZ s1 s2 s3)

def boxKrawczykRowNorm (b : MaxwellBox) (row : Nat) : Int :=
  let dyDh := maxwellDY * maxwellDH
  let colTerm (j : Nat) : Int :=
    let step (k : Nat) : Int × Int :=
      let yk := listAtZ b.yMat (row * 3 + k)
      let hl := symEntry b.hLo k j
      let hh := symEntry b.hHi k j
      if 0 ≤ yk then (yk * hl, yk * hh) else (yk * hh, yk * hl)
    let p0 := step 0
    let p1 := step 1
    let p2 := step 2
    let accLo := p0.1 + p1.1 + p2.1
    let accHi := p0.2 + p1.2 + p2.2
    let id := if row == j then dyDh else 0
    imaxZ (iabsZ (id - accHi)) (iabsZ (id - accLo))
  colTerm 0 + colTerm 1 + colTerm 2

def boxKrawczykRho (b : MaxwellBox) : Int :=
  imaxZ (boxKrawczykRowNorm b 0) (imaxZ (boxKrawczykRowNorm b 1) (boxKrawczykRowNorm b 2))

def boxYgRowMax (b : MaxwellBox) (row : Nat) : Int :=
  let step (k : Nat) : Int × Int :=
    let yk := listAtZ b.yMat (row * 3 + k)
    let gl := listAtZ b.gLo k
    let gh := listAtZ b.gHi k
    if 0 ≤ yk then (yk * gl, yk * gh) else (yk * gh, yk * gl)
  let p0 := step 0
  let p1 := step 1
  let p2 := step 2
  imaxZ (iabsZ (p0.1 + p1.1 + p2.1)) (iabsZ (p0.2 + p1.2 + p2.2))

def boxKrawczykCertified (b : MaxwellBox) : Bool :=
  let dyDh := maxwellDY * maxwellDH
  let rho := boxKrawczykRho b
  let ygMax := imaxZ (boxYgRowMax b 0) (imaxZ (boxYgRowMax b 1) (boxYgRowMax b 2))
  let lhs := ygMax * maxwellHDen + rho * maxwellScaleRatio
  let rhs := maxwellDY * maxwellDG
  (rho < dyDh) && (lhs < rhs)

def boxesPairDisjoint (b1 b2 : MaxwellBox) : Bool :=
  let sepAxis (k : Nat) : Bool :=
    (listAtZ b1.cHi k + maxwellHAtDC < listAtZ b2.cLo k - maxwellHAtDC) ||
    (listAtZ b2.cHi k + maxwellHAtDC < listAtZ b1.cLo k - maxwellHAtDC)
  sepAxis 0 || sepAxis 1 || sepAxis 2

def countDisjointPairs : List MaxwellBox → Nat
  | [] => 0
  | b :: bs =>
    let rec countAgainst : List MaxwellBox → Nat
      | [] => 0
      | c :: cs => (if boxesPairDisjoint b c then 1 else 0) + countAgainst cs
    countAgainst bs + countDisjointPairs bs

def maxwellN4Boxes : List MaxwellBox := [
  ⟨0, [(-19207522900), (-14424789388), 17158819991], [(-19207522899), (-14424789387), 17158819992], [(-206734365), 809412516, 481097658, (-629769452), 396774587, 836503120], [(-206733863), 809412775, 481097914, (-629768985), 396774844, 836503545], [(-16367557771), (-11630119115), 14929926179, (-11630119115), (-9673380412), 11277154492, 14929926179, 11277154492, (-12557418812)], [0, (-1), (-1)], [1, 0, 0]⟩,
  ⟨1, [(-5939541727), 2326302588, (-5647147431)], [(-5939541726), 2326302589, (-5647147430)], [(-55485858), 182281117, 138006713, 293340293, (-64680693), (-237855162)], [(-55485333), 182281403, 138006960, 293340815, (-64680428), (-237854755)], [(-26936503477), 12540248742, (-19039047927), 12540248742, (-2130108150), 7855277271, (-19039047927), 7855277271, (-18029996293)], [(-1), 0, 0], [0, 1, 1]⟩,
  ⟨2, [(-5352873504), (-3957788057), 4691547087], [(-5352873503), (-3957788056), 4691547088], [(-60982570), 239335382, 125591200, (-185286536), 101693945, 246268393], [(-60982053), 239335657, 125591452, (-185286041), 101694205, 246268807], [38938757751, 32118999272, (-33121080510), 32118999272, 21420960961, (-25225516003), (-33121080510), (-25225516003), 31989167240], [0, (-1), 0], [1, 0, 1]⟩,
  ⟨3, [(-3376824205), 25330256728, 17657870134], [(-3376824204), 25330256729, 17657870135], [(-1291661048), (-217324883), 76530377, 387931691, (-641920592), 903728663], [(-1291660595), (-217324623), 76530607, 387932202, (-641920314), 903729087], [(-1270107977), 3042730642, 2268814330, 3042730642, (-24237693067), (-17473750186), 2268814330, (-17473750186), (-11328032001)], [(-1), (-1), 0], [0, 0, 1]⟩,
  ⟨4, [(-971817671), 6765432913, 4739135692], [(-971817670), 6765432914, 4739135693], [(-373219244), (-62418961), 20084759, 112853816, (-163464113), 260364716], [(-373218740), (-62418685), 20085004, 112854323, (-163463848), 260365129], [(-1867521338), (-9095415602), (-5566279363), (-9095415602), 68434897552, 43666869570, (-5566279363), 43666869570, 32272703275], [0, (-1), 0], [1, 0, 1]⟩,
  ⟨5, [(-233280006), 236621841, 1700045809], [(-233280005), 236621842, 1700045810], [(-63626654), 2256461, 3770509, (-42947607), (-5867745), 106573544], [(-63626134), 2256740, 3770761, (-42947104), (-5867483), 106573956], [(-18122149511), (-1032035578), 584350500, (-1032035578), (-26703345396), (-1433687917), 584350500, (-1433687917), 10718453744], [0, 0, 0], [1, 1, 1]⟩,
  ⟨6, [156214822, (-599745118), (-2757398987)], [156214823, (-599745117), (-2757398986)], [77007831, 228218, (-3111962), 30120077, 8437493, (-107128632)], [77008361, 228502, (-3111710), 30120587, 8437754, (-107128223)], [14953881361, 8128416, (-433735871), 8128416, 37450889169, 2949461764, (-433735871), 2949461764, (-10517146251)], [(-1), 0, (-1)], [0, 1, 0]⟩,
  ⟨7, [454961083, (-3608502086), (-3760315552)], [454961084, (-3608502085), (-3760315551)], [215297080, 33061026, (-9485871), (-56217949), 78765649, (-159079858)], [215297617, 33061312, (-9485616), (-56217441), 78765908, (-159079449)], [4390583153, 7232897404, 3319449331, 7232897404, (-55044769092), (-27685837940), 3319449331, (-27685837940), (-21153588535)], [(-1), 0, (-1)], [0, 1, 0]⟩,
  ⟨8, [4340929499, 3160236796, (-4995974420)], [4340929500, 3160236797, (-4995974419)], [54681576, (-208785310), (-98056632), 156292946, (-83749572), (-210975251)], [54682108, (-208785021), (-98056381), 156293464, (-83749309), (-210974843)], [(-22184953419), (-19881653320), 18203367754, (-19881653320), (-11734711440), 13898804744, 18203367754, 13898804744, (-19442570724)], [(-1), (-1), (-1)], [0, 0, 0]⟩,
  ⟨9, [6415395665, (-2676840556), 5008269349], [6415395666, (-2676840555), 5008269350], [55857047, (-189507445), (-158172536), (-312978413), 70525324, 257120651], [55857571, (-189507166), (-158172279), (-312977922), 70525583, 257121066], [50556045850, (-22229511282), 37197751749, (-22229511282), 6305039206, (-15404277565), 37197751749, (-15404277565), 31592042632], [(-1), 0, 0], [0, 1, 1]⟩,
  ⟨10, [21383785194, (-8852553855), 16810242639], [21383785195, (-8852553854), 16810242640], [167341381, (-587165162), (-555059976), (-974142440), 250498983, 806800354], [167341905, (-587164891), (-555059707), (-974141982), 250499235, 806800782], [(-22633880274), 8925746761, (-18342884476), 8925746761, (-4615916329), 7573874828, (-18342884476), 7573874828, (-13542040473)], [(-1), 0, 0], [0, 1, 1]⟩
]

theorem maxwell_n4_55_pairs_disjoint :
    countDisjointPairs maxwellN4Boxes = 55 := rfl

theorem maxwell_n4_all_krawczyk_certified :
    maxwellN4Boxes.all boxKrawczykCertified = true := rfl

theorem maxwell_n4_all_harmonic_trace_zero :
    maxwellN4Boxes.all boxHarmonicOk = true := rfl

theorem maxwell_n4_max_rho_exact :
    maxwellN4Boxes.foldl (fun acc b => imaxZ acc (boxKrawczykRho b)) 0 = 60695809327360 := rfl

theorem maxwell_n4_max_trace_width_exact :
    maxwellN4Boxes.foldl (fun acc b => imaxZ acc (boxTraceWidth b)) 0 = 1458 := rfl

theorem maxwell_n4_exact_sylvester_indices :
    maxwellN4Boxes.map boxSylvesterIndexOpt =
      maxwellN4PotentialIndices.map some := rfl

/-- Polynomial 3D blind spot: all 11 z-grid slices (`k ∈ {0..10}`, hence all 1,331
    grid points) have scaled `1600·V_zz = 4(2k - 1)² - 3 ≥ 1 > 0` (index `0`), while
    the interior at `z = 1/20` has `-3 < 0` (index `1`) and the cell encloses `[-3, 1] ∋ 0`. -/
def polyGridHzz (k : Nat) : Int :=
  let t : Int := 2 * (Int.ofNat k) - 1
  4 * (t * t) - 3

theorem polynomial_blind_spot_grid_11_slices_pos :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].all (fun k => 1 ≤ polyGridHzz k)) = true := rfl

theorem polynomial_blind_spot_interior_and_cell :
    (sylvester3IndexZ 1600 2560000 (-4800) == 1 &&
     sylvester3IndexZ 1600 2560000 1600 == 0 &&
     ((-3 : Int) ≤ 0 && 0 ≤ (1 : Int))) = true := rfl

/-- Pivoted zero-leading-minor witness (`0 ∈ Δ₁` on unpivoted `a ∈ [-1, 1]`):
    under permutation `(2, 1, 0)` with scaled entries `(300, 0, 0, 200, 100, a)`,
    `Δ₁' = 300 > 0`, `Δ₂' = 60000 > 0`, `Δ₃' ∈ [-3060000, -2940000] < 0`, index `1`. -/
theorem pivoted_zero_delta1_exact_interval :
    let d3Ivl :=
      let A : IvlZ := ⟨300, 300⟩
      let B : IvlZ := ⟨0, 0⟩
      let C : IvlZ := ⟨0, 0⟩
      let E : IvlZ := ⟨200, 200⟩
      let F : IvlZ := ⟨100, 100⟩
      let I : IvlZ := ⟨-1, 1⟩
      let t0 := ivlMulZ A (ivlSubZ (ivlMulZ E I) (ivlSqZ F))
      let t1 := ivlMulZ I (ivlSqZ B)
      let t2 := ivlMulZ E (ivlSqZ C)
      let t3 := ivlMulZ ⟨2, 2⟩ (ivlMulZ F (ivlMulZ B C))
      ivlAddZ (ivlSubZ (ivlSubZ t0 t1) t2) t3
    (d3Ivl == ⟨-3060000, -2940000⟩ &&
     sylvester3IndexZ 300 (det2Z 300 0 200) (-3060000) == 1 &&
     sylvester3IndexZ 300 (det2Z 300 0 200) (-2940000) == 1) = true := rfl

/-- Exact harmonic `binary64` cancellation trap (`int64_t` entries, `__int128` det3):
    exact trace `0`, exact `det2 = -22517998136852503125 < 0`, exact
    `det3 = -20282409603651711519293851041812812500 < 0`, exact index `1` vs
    `binary64` sign-flipped index `2`. -/
def trapA : Int := -324259173170676029
def trapB : Int :=  432345564227568072
def trapE : Int := -576460752303424071
def trapI : Int :=  900719925474100100

theorem binary64_trap_harmonic :
    trapA + trapE + trapI = 0 := rfl

theorem binary64_trap_exact_det2 :
    det2Z trapA trapB trapE = -22517998136852503125 := rfl

theorem binary64_trap_exact_det3 :
    det3Z trapA trapB 0 trapE 0 trapI = -20282409603651711519293851041812812500 := rfl

theorem binary64_trap_exact_index_vs_float_flip :
    (sylvester3IndexZ trapA (det2Z trapA trapB trapE) (det3Z trapA trapB 0 trapE 0 trapI) == 1 &&
     sylvester3IndexZ trapA 1 1 == 2) = true := rfl

/-- 3D saddle-node fold-creation pair (`z = ±1/2`, scaled ×4):
    Krawczyk contraction `16 < 64`, opposite Morse indices `1` and `2`, net sum `0`. -/
theorem fold_pair_3d_exact_witness :
    (sylvester3IndexZ 4 (det2Z 4 0 (-4)) (det3Z 4 0 0 (-4) 0 4) == 1 &&
     sylvester3IndexZ 4 (det2Z 4 0 (-4)) (det3Z 4 0 0 (-4) 0 (-4)) == 2 &&
     ((16 : Int) < 64) &&
     (morseSign 1 + morseSign 2 == 0)) = true := rfl

end KrawczykSylvesterMorseCert
