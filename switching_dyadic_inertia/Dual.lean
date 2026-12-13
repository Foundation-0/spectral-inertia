prelude
import Init.Data.Nat.Basic

/-!
A homogeneous rational certificate. Clear a common positive denominator in
each continuous generator or write a discrete map as N/d. A signed numerator
(p,q) means p - q. Cross-addition avoids quotient and extensionality principles.
-/
namespace Switching

abbrev Z := Nat × Nat
def plus (a b : Z) : Z := (a.1 + b.1, a.2 + b.2)
def mul (a b : Z) : Z := (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)
def neg (u : Z) : Z := (u.2, u.1)
def sub (u v : Z) : Z := plus u (neg v)
def same (a b : Z) : Prop := a.1 + b.2 = b.1 + a.2

theorem shuffle (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c, Nat.add_assoc]

theorem plusSame {a b c d : Z} (ab : same a b) (cd : same c d) :
    same (plus a c) (plus b d) := by
  unfold same at *
  unfold plus
  exact (shuffle a.1 c.1 b.2 d.2).trans
    ((congr (congrArg Nat.add ab) cd).trans (shuffle b.1 a.2 d.1 c.2))

theorem mulSame (a : Z) {x y : Z} (h : same x y) : same (mul a x) (mul a y) := by
  have k : x.2 + y.1 = y.2 + x.1 :=
    (Nat.add_comm x.2 y.1).trans (h.symm.trans (Nat.add_comm _ _))
  change a.1*x.1 + a.2*x.2 + (a.1*y.2 + a.2*y.1) =
    a.1*y.1 + a.2*y.2 + (a.1*x.2 + a.2*x.1)
  unfold same at h
  rw [shuffle, shuffle (a.1*y.1), ← Nat.mul_add, ← Nat.mul_add, h, k,
      Nat.mul_add, Nat.mul_add]

theorem mulPlus (a b c : Z) : mul a (plus b c) = plus (mul a b) (mul a c) := by
  unfold plus mul
  dsimp
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, shuffle,
      shuffle (a.1*b.2) (a.1*c.2)]

variable {ι κ : Type}
abbrev Vec (ι : Type) := ι → Z
abbrev Mat (ι : Type) := ι → ι → Z

def total (f : ι → Z) : List ι → Z
  | List.nil => (0, 0)
  | i :: is => plus (f i) (total f is)

theorem totalSame {f g : ι → Z} (h : ∀ i, same (f i) (g i)) (xs : List ι) :
    same (total f xs) (total g xs) := by
  induction xs with
  | nil => rfl
  | cons i _ ih => exact plusSame (h i) ih

theorem totalPlus (f g : ι → Z) (xs : List ι) :
    total (fun i => plus (f i) (g i)) xs = plus (total f xs) (total g xs) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change plus (plus (f i) (g i)) _ = plus (plus (f i) (total f is)) (plus (g i) (total g is))
    rw [ih]
    unfold plus
    dsimp
    rw [shuffle, shuffle (f i).2 (g i).2]

theorem totalZero (xs : List ι) : total (fun _ => (0, 0)) xs = (0, 0) := by
  induction xs with
  | nil => rfl
  | cons i is ih => rw [total, ih]; rfl

def add (A B : Mat ι) : Mat ι := fun i j => plus (A i j) (B i j)
def equal (A B : Mat ι) : Prop := ∀ i j, same (A i j) (B i j)
def outer (v w : Vec ι) : Mat ι := fun i j => mul (v i) (w j)
def gram (v : Vec ι) : Mat ι := outer v v
def applyMat (axes : List ι) (A : Mat ι) (v : Vec ι) : Vec ι :=
  fun i => total (fun j => mul (A i j) (v j)) axes

/-- Sign data of a linear functional. The argument works unchanged for a
real trace pairing. The next definitions construct the rational instance. -/
structure Signs (ι : Type) where
  neg : Mat ι → Prop
  nonneg : Mat ι → Prop
  addNeg : ∀ {X Y}, neg X → neg Y → neg (add X Y)
  addNonneg : ∀ {X Y}, nonneg X → nonneg Y → nonneg (add X Y)
  origin : nonneg (fun _ _ => (0, 0))
  clash : ∀ {X Y}, equal X Y → neg X → nonneg Y → False

def tr (axes : List ι) (P X : Mat ι) : Z :=
  total (fun i => total (fun j => mul (P i j) (X j i)) axes) axes

theorem trSame (axes : List ι) (P : Mat ι) {X Y : Mat ι} (h : equal X Y) :
    same (tr axes P X) (tr axes P Y) :=
  totalSame (fun i => totalSame (fun j => mulSame (P i j) (h j i)) axes) axes

theorem totalCongr {f g : ι → Z} (h : ∀ i, f i = g i) (xs : List ι) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change plus (f i) (total f is) = plus (g i) (total g is)
    rw [h, ih]

theorem trAdd (axes : List ι) (P X Y : Mat ι) :
    tr axes P (add X Y) = plus (tr axes P X) (tr axes P Y) := by
  unfold tr add
  refine Eq.trans ?_ (totalPlus _ _ axes)
  apply totalCongr
  intro i
  refine Eq.trans ?_ (totalPlus _ _ axes)
  exact totalCongr (fun j => mulPlus (P i j) (X j i) (Y j i)) axes

def rationalTrace (axes : List ι) (P : Mat ι) : Signs ι where
  neg X := (tr axes P X).1 < (tr axes P X).2
  nonneg X := (tr axes P X).2 ≤ (tr axes P X).1
  addNeg := by
    intro X Y hx hy
    rw [trAdd]
    exact Nat.add_lt_add hx hy
  addNonneg := by
    intro X Y hx hy
    rw [trAdd]
    exact Nat.add_le_add hx hy
  origin := by
    change (total (fun _ : ι => total (fun _ => (0,0)) axes) axes).2 ≤
      (total (fun _ : ι => total (fun _ => (0,0)) axes) axes).1
    rw [totalZero, totalZero]
    exact Nat.le_refl _
  clash := by
    intro X Y h hx hy
    have c := trSame axes P h
    unfold same at c
    have k := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hx _)
      (Nat.add_le_add_left hy (tr axes P X).2)
    rw [c, Nat.add_comm] at k
    exact Nat.lt_irrefl _ k

def nonzero (v : Vec ι) := Exists (fun i => (v i).1 ≠ (v i).2)

/-- A nonempty sum of mode-labelled rank-one tests. Each term represents
the contribution of vvᵀ to the corresponding dual multiplier. -/
inductive Tests (ι κ : Type) where
  | one (k : κ) (v : Vec ι) (nz : nonzero v)
  | join (left right : Tests ι κ)

def dual (F : κ → Vec ι → Mat ι) : Tests ι κ → Mat ι
  | .one k v _ => F k v
  | .join x y => add (dual F x) (dual F y)

/-- Empty factors allow the residual to vanish. -/
def residual : List (Vec ι) → Mat ι
  | List.nil => fun _ _ => (0, 0)
  | v :: vs => add (gram v) (residual vs)

def Common (F : κ → Vec ι → Mat ι) (P : Signs ι) : Prop :=
  (∀ v, P.nonneg (gram v)) ∧
  (∀ k v, nonzero v → P.neg (F k v))

theorem farkas {F : κ → Vec ι → Mat ι} (tests : Tests ι κ) (vs : List (Vec ι))
    (balance : equal (dual F tests) (residual vs)) (P : Signs ι) : ¬ Common F P := by
  intro h
  have left (t : Tests ι κ) : P.neg (dual F t) := by
    induction t with
    | one k v nz => exact h.2 k v nz
    | join _ _ hl hr => exact P.addNeg hl hr
  have right (ys : List (Vec ι)) : P.nonneg (residual ys) := by
    induction ys with
    | nil => exact P.origin
    | cons v _ ih => exact P.addNonneg (h.1 v) ih
  exact P.clash balance (left tests) (right vs)

/-- A(vvᵀ) + (vvᵀ)Aᵀ. -/
def flow (axes : List ι) (A : κ → Mat ι) (k : κ) (v : Vec ι) : Mat ι :=
  let w := applyMat axes (A k) v
  add (outer w v) (outer v w)

/-- N(vvᵀ)Nᵀ - d²(vvᵀ), for M = N/d. -/
def step (axes : List ι) (N : κ → Mat ι) (d : Nat) (k : κ) (v : Vec ι) : Mat ι :=
  let w := applyMat axes (N k) v
  let u := fun i => mul (d, 0) (v i)
  add (gram w) (outer u (fun i => ((u i).2, (u i).1)))

/-- xᵀ P y with the scalar products written in trace order. -/
def form (axes : List ι) (P : Mat ι) (x y : Vec ι) : Z :=
  total (fun i => total (fun j => mul (P i j) (mul (y j) (x i))) axes) axes

theorem totalNeg (f : ι → Z) (xs : List ι) :
    total (fun i => neg (f i)) xs = neg (total f xs) := by
  induction xs with
  | nil => rfl
  | cons i is ih => rw [total, ih]; rfl

theorem trFlow (axes : List ι) (P : Mat ι) (A : κ → Mat ι) (k : κ) (v : Vec ι) :
    tr axes P (flow axes A k v) =
      plus (form axes P v (applyMat axes (A k) v))
           (form axes P (applyMat axes (A k) v) v) := by
  unfold flow
  exact trAdd _ _ _ _

theorem trStep (axes : List ι) (P : Mat ι) (N : κ → Mat ι) (d : Nat) (k : κ) (v : Vec ι) :
    let w := applyMat axes (N k) v
    let u := fun i => mul (d, 0) (v i)
    tr axes P (step axes N d k v) = sub (form axes P w w) (form axes P u u) := by
  intro w u
  change tr axes P (add (gram w) (outer u (fun i => neg (u i)))) =
    plus (tr axes P (gram w)) (neg (tr axes P (gram u)))
  rw [trAdd]
  apply congrArg
  exact (totalCongr (fun i => totalNeg (fun j => mul (P i j) (mul (u j) (u i))) axes)
    axes).trans (totalNeg _ axes)

def negative (a : Z) := a.1 < a.2
def nonnegative (a : Z) := a.2 ≤ a.1

/-- Weak positivity of P already suffices for the contradiction. -/
def FlowLyapunov (axes : List ι) (A : κ → Mat ι) (P : Mat ι) : Prop :=
  (∀ v, nonnegative (form axes P v v)) ∧
  (∀ k v, nonzero v →
    negative (plus (form axes P v (applyMat axes (A k) v))
                   (form axes P (applyMat axes (A k) v) v)))

def StepLyapunov (axes : List ι) (N : κ → Mat ι) (d : Nat) (P : Mat ι) : Prop :=
  (∀ v, nonnegative (form axes P v v)) ∧
  (∀ k v, nonzero v →
    let w := applyMat axes (N k) v
    let u := fun i => mul (d, 0) (v i)
    negative (sub (form axes P w w) (form axes P u u)))

theorem flowTrace {axes : List ι} {A : κ → Mat ι} {P : Mat ι}
    (h : FlowLyapunov axes A P) : Common (flow axes A) (rationalTrace axes P) := by
  refine And.intro h.1 ?_
  intro k v nz
  change negative (tr axes P (flow axes A k v))
  rw [trFlow]
  exact h.2 k v nz

theorem stepTrace {axes : List ι} {N : κ → Mat ι} {d : Nat} {P : Mat ι}
    (h : StepLyapunov axes N d P) : Common (step axes N d) (rationalTrace axes P) := by
  refine And.intro h.1 ?_
  intro k v nz
  change negative (tr axes P (step axes N d k v))
  rw [trStep]
  exact h.2 k v nz

theorem continuous (axes : List ι) (A : κ → Mat ι) (tests : Tests ι κ)
    (vs : List (Vec ι)) (h : equal (dual (flow axes A) tests) (residual vs))
    (P : Signs ι) : ¬ Common (flow axes A) P :=
  farkas tests vs h P

theorem discrete (axes : List ι) (N : κ → Mat ι) (d : Nat) (_hd : 0 < d)
    (tests : Tests ι κ) (vs : List (Vec ι))
    (h : equal (dual (step axes N d) tests) (residual vs))
    (P : Signs ι) : ¬ Common (step axes N d) P :=
  farkas tests vs h P

theorem continuousQ (axes : List ι) (A : κ → Mat ι) (tests : Tests ι κ)
    (vs : List (Vec ι)) (h : equal (dual (flow axes A) tests) (residual vs))
    (P : Mat ι) : ¬ FlowLyapunov axes A P :=
  fun hp => continuous axes A tests vs h (rationalTrace axes P) (flowTrace hp)

theorem discreteQ (axes : List ι) (N : κ → Mat ι) (d : Nat) (hd : 0 < d)
    (tests : Tests ι κ) (vs : List (Vec ι))
    (h : equal (dual (step axes N d) tests) (residual vs))
    (P : Mat ι) : ¬ StepLyapunov axes N d P :=
  fun hp => discrete axes N d hd tests vs h (rationalTrace axes P) (stepTrace hp)

namespace Cubic

inductive Axis where | x | y | z
open Axis

def axes := x :: y :: z :: List.nil
def row (a b c : Z) : Vec Axis
  | x => a
  | y => b
  | z => c

def W : Mat Axis
  | x => row (0,0) (0,4) (0,0)
  | y => row (4,0) (0,0) (1,0)
  | z => row (1,0) (0,0) (0,0)

def minusId : Mat Axis
  | x => row (0,1) (0,0) (0,0)
  | y => row (0,0) (0,1) (0,0)
  | z => row (0,0) (0,0) (0,1)

abbrev Mask := Bool × Bool × Bool
def active (m : Mask) : Axis → Bool
  | x => m.1
  | y => m.2.1
  | z => m.2.2

def generator (d : Nat) (w : Mat Axis) (mask : Mask) : Mat Axis :=
  fun i j =>
    let base := mul (d,0) (minusId i j)
    if active mask i then plus base (w i j) else base

def mode := generator 1 W

def pos (u : Z) : Bool := decide (u.2 < u.1)

def minor (A : Mat Axis) (i j k l : Axis) : Z :=
  sub (mul (A i k) (A j l)) (mul (A i l) (A j k))

def det (A : Mat Axis) : Z :=
  plus (sub (mul (A x x) (minor A y z y z)) (mul (A x y) (minor A y z x z)))
       (mul (A x z) (minor A y z x y))

/-- Coefficients of det(sI − A), including the strict cubic Routh test. -/
def routh (A : Mat Axis) : Bool :=
  let a := neg (plus (A x x) (plus (A y y) (A z z)))
  let b := plus (minor A x y x y) (plus (minor A y z y z) (minor A x z x z))
  let c := neg (det A)
  pos a && pos b && pos c && pos (sub (mul a b) c)

theorem allModes (a b c : Bool) : routh (mode (a,b,c)) = true := by
  cases a <;> cases b <;> cases c <;> rfl

def B : Mat Axis := fun i j => neg (mode (true,true,true) i j)

def principal (A : Mat Axis) : Bool :=
  pos (A x x) && pos (A y y) && pos (A z z) &&
  pos (minor A x y x y) && pos (minor A x z x z) && pos (minor A y z y z) &&
  pos (det A)

theorem pMatrix : principal B = true := rfl

/-- With d = (5,-4,0), B * (1,1,1) = d. -/
theorem activeEquilibrium (i : Axis) :
    same (applyMat axes B (fun _ => (1,0)) i) (row (5,0) (0,4) (0,0) i) := by
  cases i <;> rfl

def tests : Tests Axis Mask :=
  .join (.one (true,false,false)
          (row (1,0) (0,1) (0,0)) ⟨x, (fun h : 1 = 0 => Nat.noConfusion h)⟩)
        (.one (false,true,false)
          (row (1,0) (1,0) (0,0)) ⟨x, (fun h : 1 = 0 => Nat.noConfusion h)⟩)

def factors := row (2,0) (0,0) (0,0) :: row (0,0) (2,0) (0,0) :: List.nil

/-- The residual is diag(4,4,0). -/
theorem balance : equal (dual (flow axes mode) tests) (residual factors) := by
  intro i j
  cases i <;> cases j <;> rfl

theorem noCommon (P : Signs Axis) : ¬ Common (flow axes mode) P :=
  continuous axes mode tests factors balance P

theorem noRational (P : Mat Axis) : ¬ FlowLyapunov axes mode P :=
  continuousQ axes mode tests factors balance P

namespace Sabau

/-- Equation (2) in arXiv:2612.10134v1, scaled by 20. -/
def weights : Mat Axis
  | x => row (0,114) (0,38) (57,0)
  | y => row (76,0) (19,0) (57,0)
  | z => row (0,0) (0,76) (19,0)

def mode20 := generator 20 weights

theorem allModes (a b c : Bool) : routh (mode20 (a,b,c)) = true := by
  cases a <;> cases b <;> cases c <;> rfl

def B20 : Mat Axis := fun i j => neg (mode20 (true,true,true) i j)

theorem pMatrix : principal B20 = true := rfl

/-- The active solution has common denominator 912742. -/
theorem activeEquilibrium (i : Axis) :
    same (applyMat axes B20 (row (4333,0) (912818,0) (906966,0)) i)
         (mul (912742,0) (row (0,18) (0,56) (77,0) i)) := by
  cases i <;> rfl

def tests20 : Tests Axis Mask :=
  .join (.one (false,true,false)
          (row (0,0) (1,0) (1,0)) ⟨y, (fun h : 1 = 0 => Nat.noConfusion h)⟩)
        (.one (false,false,true)
          (row (0,0) (1,0) (0,1)) ⟨y, (fun h : 1 = 0 => Nat.noConfusion h)⟩)

def factors20 :=
  row (0,0) (8,0) (0,2) :: row (0,0) (2,0) (0,1) :: row (0,0) (1,0) (0,1) ::
  row (0,0) (1,0) (0,0) :: row (0,0) (1,0) (0,0) :: row (0,0) (1,0) (0,0) ::
  row (0,0) (0,0) (10,0) :: row (0,0) (0,0) (2,0) :: List.nil

/-- The lower block of the scaled residual is [[72,-19],[-19,110]]. -/
theorem balance : equal (dual (flow axes mode20) tests20) (residual factors20) := by
  intro i j
  cases i <;> cases j <;> rfl

theorem noCommon (P : Signs Axis) : ¬ Common (flow axes mode20) P :=
  continuous axes mode20 tests20 factors20 balance P

theorem noRational (P : Mat Axis) : ¬ FlowLyapunov axes mode20 P :=
  continuousQ axes mode20 tests20 factors20 balance P

end Sabau

end Cubic

namespace Pair
inductive Axis where | x | y
open Axis

def axes := x :: y :: List.nil
def row (a b : Z) : Vec Axis
  | x => a
  | y => b

def numerator : Bool → Mat Axis
  | false => fun i => match i with
    | x => row (0,0) (3,0)
    | y => row (0,0) (0,0)
  | true => fun i => match i with
    | x => row (0,0) (0,0)
    | y => row (0,3) (0,0)

def tests : Tests Axis Bool :=
  .join (.one false (row (0,0) (1,0)) ⟨y, (fun h : 1 = 0 => Nat.noConfusion h)⟩)
        (.one true (row (1,0) (0,0)) ⟨x, (fun h : 1 = 0 => Nat.noConfusion h)⟩)

def factors := row (2,0) (0,0) :: row (1,0) (0,0) ::
               row (0,0) (2,0) :: row (0,0) (1,0) :: List.nil

/-- The unscaled residual is (5/4)I. -/
theorem balance : equal (dual (step axes numerator 2) tests) (residual factors) := by
  intro i j
  cases i <;> cases j <;> rfl

theorem noCommon (P : Signs Axis) : ¬ Common (step axes numerator 2) P :=
  discrete axes numerator 2 (Nat.zero_lt_succ 1) tests factors balance P

theorem noRational (P : Mat Axis) : ¬ StepLyapunov axes numerator 2 P :=
  discreteQ axes numerator 2 (Nat.zero_lt_succ 1) tests factors balance P

/-- The alternating product has eigenvalue -9/4 along e₁. -/
theorem product :
    (∀ i, same (applyMat axes (numerator false)
      (applyMat axes (numerator true) (row (1,0) (0,0))) i)
        (row (0,9) (0,0) i)) ∧ 2*2 < 9 := by
  refine And.intro ?_ (by decide)
  intro i
  cases i <;> rfl

/-- Matrix numerator for denominator 2(u+v). -/
def mixture (u v : Nat) : Mat Axis := fun i j =>
  plus (mul (numerator false i j) (u,0)) (mul (numerator true i j) (v,0))

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem mixedCoefficients (u v : Nat) :
    let A := mixture u v
    plus (A x x) (A y y) = (0,0) ∧
      sub (mul (A x x) (A y y)) (mul (A x y) (A y x)) = (9*(u*v),0) := by
  intro A
  unfold A mixture numerator row sub neg plus mul
  dsimp
  repeat rw [Nat.zero_mul]
  repeat rw [Nat.zero_add]
  refine And.intro rfl ?_
  change (3*u*(3*v),0) = (3*3*(u*v),0)
  rw [assoc 3 u, ← assoc u, Nat.mul_comm u 3, assoc 3 u, ← assoc 3 3]

theorem crossBound {u v : Nat} (h : u ≤ v) : u*v + u*v ≤ u*u + v*v := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step w hw ih =>
    rw [Nat.mul_succ, Nat.mul_succ w.succ, Nat.succ_mul, shuffle,
        Nat.add_assoc (w*w) w, ← Nat.add_assoc (u*u) (w*w)]
    exact Nat.add_le_add ih (Nat.add_le_add hw (Nat.le.step hw))

theorem fourBound (u v : Nat) : 4*(u*v) ≤ (u+v)*(u+v) := by
  have h : u*v + u*v ≤ u*u + v*v := by
    cases Nat.le_total u v with
    | inl uv => exact crossBound uv
    | inr vu => rw [Nat.mul_comm u v, Nat.add_comm (u*u)]; exact crossBound vu
  have q : 4*(u*v) = u*v + u*v + (u*v + u*v) := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one, Nat.add_assoc]
  rw [q, Nat.mul_add, Nat.mul_comm (u+v) u, Nat.mul_comm (u+v) v,
      Nat.mul_add, Nat.mul_add, Nat.mul_comm v u, Nat.add_comm (u*v) (v*v), shuffle (u*u)]
  exact Nat.add_le_add h (Nat.le_refl _)

/-- For rational convex weights u/(u+v), v/(u+v) the trace vanishes and
the determinant is 9uv/(4(u+v)²). This is the strict radius-7/8 test. -/
theorem convexSchur (u v : Nat) (h : 0 < u+v) :
    16*(9*(u*v)) < 49*((u+v)*(u+v)) := by
  rw [← assoc 16 9]
  change 36*4*(u*v) < _
  rw [assoc 36 4]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 36 (fourBound u v))
    (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos h h))

end Pair

#print axioms shuffle
#print axioms plusSame
#print axioms mulSame
#print axioms mulPlus
#print axioms totalSame
#print axioms totalPlus
#print axioms totalZero
#print axioms trSame
#print axioms totalCongr
#print axioms trAdd
#print axioms totalNeg
#print axioms trFlow
#print axioms trStep
#print axioms flowTrace
#print axioms stepTrace
#print axioms farkas
#print axioms continuous
#print axioms discrete
#print axioms continuousQ
#print axioms discreteQ
#print axioms Cubic.allModes
#print axioms Cubic.pMatrix
#print axioms Cubic.activeEquilibrium
#print axioms Cubic.balance
#print axioms Cubic.noCommon
#print axioms Cubic.noRational
#print axioms Cubic.Sabau.allModes
#print axioms Cubic.Sabau.pMatrix
#print axioms Cubic.Sabau.activeEquilibrium
#print axioms Cubic.Sabau.balance
#print axioms Cubic.Sabau.noCommon
#print axioms Cubic.Sabau.noRational
#print axioms Pair.product
#print axioms Pair.assoc
#print axioms Pair.mixedCoefficients
#print axioms Pair.crossBound
#print axioms Pair.fourBound
#print axioms Pair.convexSchur
#print axioms Pair.balance
#print axioms Pair.noCommon
#print axioms Pair.noRational
end Switching
