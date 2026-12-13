prelude
import Init.Data.Nat.Basic
import Init.Data.Int.Basic

/- Coordinates are in units of 1/2048. The arrow matrix has leading block
   I₃ and border (1,1,1). Elimination subtracts three units from its last
   entry. In units of 1/2048² the residual is distance² + damping - 16.
   The proof below keeps both sides non-negative to work on the whole
   non-negative real line as well as on rational coordinates. -/
namespace Tiles

def gap (x y : Nat) : Nat := x - y + (y - x)
def sq (x : Nat) := x*x

def bottom (x y g : Nat) : Int :=
  .ofNat (3 * sq 2048 + sq (gap x 528) + sq (gap y 1040) + g) - (16 : Int)

def det (x y g : Nat) : Int :=
  let u : Int := .ofNat (sq 2048)
  bottom x y g - u - u - u

theorem interior : det 528 1040 0 = -16 ∧ det 528 1040 0 < 0 :=
  ⟨rfl, by decide⟩

theorem repairThreshold : det 528 1040 16 = 0 ∧ det 528 1040 20 = 4 :=
  ⟨rfl, rfl⟩

/- On the endpoint grids one of the two axes alone separates every
   sample from the negative disc. Clear the common denominator n². -/
abbrev Separated (n t i : Nat) := 16 * sq n < sq (gap (2048*i) (t*n))

def axisCheck (n t : Nat) : Nat → Bool :=
  Nat.rec (decide (Separated n t 0))
    (fun i ok => ok && decide (Separated n t (i+1)))

theorem axisSound {n t m i : Nat} (pass : axisCheck n t m = true)
    (hi : i ≤ m) : Separated n t i := by
  induction m with
  | zero =>
    have e := Nat.le_antisymm hi (Nat.zero_le _)
    rw [e]
    exact of_decide_eq_true pass
  | succ m ih =>
    change (axisCheck n t m && decide (Separated n t (m+1))) = true at pass
    cases h : axisCheck n t m with
    | false =>
      rw [h] at pass
      cases pass
    | true =>
      cases Nat.lt_or_eq_of_le hi with
      | inl lt => exact ih h (Nat.le_of_lt_succ lt)
      | inr e =>
        rw [h] at pass
        rw [e]
        exact of_decide_eq_true pass

def Grid (n : Nat) : Prop :=
  ∀ i j : Nat, i ≤ n → j ≤ n →
    16 * sq n < sq (gap (2048*i) (528*n)) + sq (gap (2048*j) (1040*n))

theorem grids : Grid 15 ∧ Grid 31 ∧ Grid 63 := by
  refine ⟨fun _ _ hi _ => ?_, fun _ _ _ hj => ?_, fun _ _ hi _ => ?_⟩
  exact Nat.lt_of_lt_of_le (axisSound (n := 15) (t := 528) rfl hi) (Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le (axisSound (n := 31) (t := 1040) rfl hj) (Nat.le_add_left _ _)
  exact Nat.lt_of_lt_of_le (axisSound (n := 63) (t := 528) rfl hi) (Nat.le_add_right _ _)

theorem centre : 16 < sq (gap 1024 528) + sq (gap 1024 1040) := by decide

/-- Laws used of a non-negative ordered scalar, its natural embedding
    and its ordinary absolute distance. No density or rounding premise. -/
class Line (S : Type) [Add S] [Mul S] [LE S] [LT S] where
  val : Nat → S
  dist : S → S → S
  valAdd : ∀ a b, val (a + b) = val a + val b
  valMul : ∀ a b, val (a * b) = val a * val b
  valLt : ∀ {a b}, a < b → val a < val b
  valLe : ∀ {a b}, a ≤ b → val a ≤ val b
  reflectLt : ∀ {a b}, val a < val b → a < b
  exactDist : ∀ a b, dist (val a) (val b) = val (gap a b)
  triangle : ∀ a b c, dist a c ≤ dist b c + dist a b
  ball : ∀ {a b r}, a ≤ b + r → b ≤ a + r → dist a b ≤ r
  refl : ∀ a : S, a ≤ a
  total : ∀ a b : S, a ≤ b ∨ b ≤ a
  trans : ∀ {a b c : S}, a ≤ b → b ≤ c → a ≤ c
  strict : ∀ {a b c : S}, a < b → b ≤ c → a < c
  cancel : ∀ {a b c : S}, a + c < b + c → a < b
  mono : ∀ {a b c d : S}, a ≤ b → c ≤ d → a + c ≤ b + d
  grow : ∀ a b : S, a ≤ a + b
  mulMono : ∀ {a b c d : S}, a ≤ b → c ≤ d → a * c ≤ b * d
  distrib : ∀ a b c : S, (a + b) * c = a*c + b*c
  mulComm : ∀ a b : S, a*b = b*a
  assoc : ∀ a b c : S, a + b + c = a + (b + c)
  comm : ∀ a b : S, a + b = b + a

open Line
variable {S : Type} [Add S] [Mul S] [LE S] [LT S] [Line S]

/-- First three minors equal one. The last compares the positive and
    negative parts of the Schur complement in scaled units. -/
def Sylvester (x y : S) (g : Nat) : Prop :=
  let u := dist x (val 528)
  let v := dist y (val 1040)
  (val 0 : S) < val 1 ∧ val 16 < (u*u + v*v) + val g

def Inside (x : S) (i w : Nat) : Prop := val i ≤ x ∧ x ≤ val (i+w)

/-- The reverse triangle inequality on the closed interval. -/
theorem offset {x : S} {i r : Nat} (h : Inside x i (r+r)) (c : Nat) :
    val (gap (i+r) c) ≤ dist x (val c) + val r := by
  have left : val (i+r) ≤ x + val r := by
    rw [valAdd]
    exact mono h.1 (refl _)
  have right : x ≤ val (i+r) + val r := by
    rw [← valAdd, Nat.add_assoc]
    exact h.2
  rw [← exactDist]
  exact trans (triangle _ x _) (mono (refl _) (ball left right))

/-- The tangent bound a² − 2ar ≤ x², written without subtraction. -/
theorem tangent {a x r : S} (h : a ≤ x + r) : a*a ≤ x*x + (r*a + r*a) := by
  cases total a x with
  | inl ax => exact trans (mulMono ax ax) (grow _ _)
  | inr xa =>
    have first : a*a ≤ x*a + r*a := by
      rw [← distrib]
      exact mulMono h (refl _)
    have second : x*a ≤ x*x + r*a := by
      rw [mulComm x a]
      have step := mulMono h (refl x)
      rw [distrib] at step
      exact trans step (mono (refl _) (mulMono (refl _) xa))
    rw [← assoc]
    exact trans first (mono second (refl _))

theorem swapMiddle (a b c d : S) :
    (a+b) + (c+d) = (a+c) + (b+d) := by
  rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]

def loss (r a : Nat) := r*a + r*a

abbrev Margin (i j r g : Nat) : Prop :=
  let a := gap (i+r) 528
  let b := gap (j+r) 1040
  16 + (loss r a + loss r b) < (sq a + sq b) + g

theorem tile {x y : S} {i j r g : Nat} (ok : Margin i j r g)
    (hx : Inside x i (r+r)) (hy : Inside y j (r+r)) : Sylvester x y g := by
  let a := gap (i+r) 528
  let b := gap (j+r) 1040
  let u := dist x (val 528)
  let v := dist y (val 1040)
  let e := loss r a + loss r b
  have bound : (val (sq a + sq b) : S) ≤ (u*u + v*v) + val e := by
    unfold e loss sq
    rw [valAdd, valAdd (r*a + r*a), valAdd (r*a), valAdd (r*b),
        valMul, valMul, valMul, valMul, swapMiddle]
    exact mono (tangent (offset hx 528)) (tangent (offset hy 1040))
  have margin : (val (16 + e) : S) < val ((sq a + sq b) + g) := valLt ok
  rw [valAdd, valAdd (sq a + sq b)] at margin
  have h := strict margin (mono bound (refl _))
  rw [assoc, comm (val e : S), ← assoc] at h
  exact ⟨valLt (by decide), cancel h⟩

/- Count area in squares of side 2/2048. A tile of depth d above
   the finest grid has half-width 2^d and area 4^d. -/
def radius : Nat → Nat := Nat.rec 1 (fun _ r => r+r)
def side (d : Nat) := radius d + radius d
def capacity : Nat → Nat := Nat.rec 1 (fun _ a => (a+a)+(a+a))

theorem areaUnits (d : Nat) : capacity d = radius d * radius d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (capacity d + capacity d) + (capacity d + capacity d) =
      (radius d + radius d) * (radius d + radius d)
    rw [ih, Nat.mul_add, Nat.mul_comm (_ + _), Nat.mul_add]

/-- A selection can withhold any passing tile. Failed margins contribute
    only through their four children, or zero at the depth limit. -/
abbrev Selection := Nat → Nat → Nat → Bool

def area (keep : Selection) (g : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun i j =>
      if Margin i j 1 g then
        if keep i j 0 then 1 else 0
      else 0)
    (fun d child i j =>
      if Margin i j (radius (d+1)) g then
        if keep i j (d+1) then capacity (d+1) else 0
      else
        let u := i + side d
        let v := j + side d
        (child i j + child u j) + (child i v + child u v))

def Filled (amount cap : Nat) (P : Prop) : Prop :=
  amount ≤ cap ∧ (amount = cap → P)

/-- Full area at a branch forces full area at both children. -/
theorem join {a b u v : Nat} {P Q : Prop}
    (l : Filled a u P) (r : Filled b v Q) : Filled (a+b) (u+v) (P ∧ Q) := by
  refine ⟨Nat.add_le_add l.1 r.1, fun full => ?_⟩
  constructor
  case left => cases Nat.lt_or_eq_of_le l.1 with
    | inr e => exact l.2 e
    | inl lt =>
      have bad := Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt b)
        (Nat.add_le_add_left r.1 u)
      exact False.elim (Nat.not_lt_of_le (Nat.le_of_eq full.symm) bad)
  case right => cases Nat.lt_or_eq_of_le r.1 with
    | inr e => exact r.2 e
    | inl lt =>
      have bad := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt a)
        (Nat.add_le_add_right l.1 v)
      exact False.elim (Nat.not_lt_of_le (Nat.le_of_eq full.symm) bad)

def PositiveOn (S : Type) [Add S] [Mul S] [LE S] [LT S] [Line S]
    (i j w h g : Nat) : Prop :=
  ∀ x y : S, Inside x i w → Inside y j h → Sylvester x y g

theorem split {x : S} {i w : Nat} (h : Inside x i (w+w)) :
    Inside x i w ∨ Inside x (i+w) w := by
  cases total x (val (i+w)) with
  | inl lo => exact .inl ⟨h.1, lo⟩
  | inr hi =>
    have u : x ≤ val ((i+w)+w) := by
      rw [Nat.add_assoc]
      exact h.2
    exact .inr ⟨hi, u⟩

theorem horizontal {a b c i j w h g : Nat}
    (l : Filled a c (PositiveOn S i j w h g))
    (r : Filled b c (PositiveOn S (i+w) j w h g)) :
    Filled (a+b) (c+c) (PositiveOn S i j (w+w) h g) := by
  have both := join l r
  refine ⟨both.1, fun full x y hx hy => ?_⟩
  cases split hx with
  | inl lo => exact (both.2 full).1 x y lo hy
  | inr hi => exact (both.2 full).2 x y hi hy

theorem vertical {a b c i j w h g : Nat}
    (l : Filled a c (PositiveOn S i j w h g))
    (r : Filled b c (PositiveOn S i (j+h) w h g)) :
    Filled (a+b) (c+c) (PositiveOn S i j w (h+h) g) := by
  have both := join l r
  refine ⟨both.1, fun full x y hx hy => ?_⟩
  cases split hy with
  | inl lo => exact (both.2 full).1 x y hx lo
  | inr hi => exact (both.2 full).2 x y hx hi

theorem capacityPositive (d : Nat) : 0 < capacity d := by
  induction d with
  | zero => exact Nat.succ_pos 0
  | succ k ih =>
    have h := Nat.lt_of_lt_of_le ih (Nat.le_add_right _ (capacity k))
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem empty {P : Prop} (d : Nat) : Filled 0 (capacity d) P :=
  ⟨Nat.zero_le _, fun e => False.elim
    (Nat.not_lt_of_le (Nat.le_of_eq e.symm) (capacityPositive d))⟩

theorem leaf {i j d g : Nat} (ok : Margin i j (radius d) g) (take : Bool) :
    Filled (if take then capacity d else 0) (capacity d)
      (PositiveOn S i j (side d) (side d) g) := by
  cases take with
  | false => exact empty d
  | true => exact ⟨Nat.le_refl _, fun _ _ _ hx hy => tile ok hx hy⟩

/-- Only a partition into disjoint interiors can use the area argument.
    Here the four child rectangles are fixed by construction. Their shared
    boundaries are included in both neighbouring checks. -/
theorem zeroGap (S : Type) [Add S] [Mul S] [LE S] [LT S] [Line S]
    (keep : Selection) (g d i j : Nat) :
    Filled (area keep g d i j) (capacity d) (PositiveOn S i j (side d) (side d) g) := by
  induction d generalizing i j with
  | zero =>
    change Filled (if Margin i j 1 g then (if keep i j 0 then 1 else 0) else 0) _ _
    cases Decidable.em (Margin i j 1 g) with
    | inl ok =>
      rw [ite_eq_left ok]
      exact leaf (d := 0) ok _
    | inr ok =>
      rw [ite_eq_right ok]
      exact empty 0
  | succ d ih =>
    let child := area keep g d
    let u := i + side d
    let v := j + side d
    change Filled (if Margin i j (radius (d+1)) g then
                     (if keep i j (d+1) then capacity (d+1) else 0)
                   else (child i j + child u j) + (child i v + child u v)) _ _
    cases Decidable.em (Margin i j (radius (d+1)) g) with
    | inl ok =>
      rw [ite_eq_left ok]
      exact leaf (d := d+1) ok _
    | inr ok =>
      rw [ite_eq_right ok]
      exact vertical (horizontal (ih i j) (ih u j)) (horizontal (ih i v) (ih u v))

def keepAll : Selection := fun _ _ _ => true

/-- Exact sums in units of 1/1024². -/
theorem safeArea : area keepAll 0 9 0 0 + area keepAll 0 9 1024 0 = 524288 := rfl
theorem repairedArea : area keepAll 20 10 0 0 = 1048576 := rfl

theorem subcriticalBox (S : Type) [Add S] [Mul S] [LE S] [LT S] [Line S] :
    PositiveOn S 0 0 2048 1024 0 :=
  (horizontal (zeroGap S keepAll 0 9 0 0) (zeroGap S keepAll 0 9 1024 0)).2 safeArea

theorem repairedBox (S : Type) [Add S] [Mul S] [LE S] [LT S] [Line S] :
    PositiveOn S 0 0 2048 2048 20 :=
  (zeroGap S keepAll 20 10 0 0).2 repairedArea


/-- One step of 2⁻²⁰ equals four determinant units. At the minimiser
    strict positivity rules out every smaller non-negative step count. -/
theorem minimalRepair {k : Nat} (ok : PositiveOn S 0 0 2048 2048 (4*k)) :
    5 ≤ k := by
  have hx : Inside (val 528 : S) 0 2048 := ⟨valLe (by decide), valLe (by decide)⟩
  have hy : Inside (val 1040 : S) 0 2048 := ⟨valLe (by decide), valLe (by decide)⟩
  have h := (ok _ _ hx hy).2
  rw [exactDist, exactDist, ← valMul, ← valMul, ← valAdd, ← valAdd] at h
  change (val 16 : S) < val (0 + 4*k) at h
  rw [Nat.zero_add] at h
  exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_le
    (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ lt)) (reflectLt h))

/-- Omitting the south-west leaf loses exactly 1/16 of the unit box. -/
theorem missing :
    area (fun i j _ => decide (i+j > 0)) 20 10 0 0 = 983040 := rfl

#print axioms interior
#print axioms repairThreshold
#print axioms axisSound
#print axioms grids
#print axioms centre
#print axioms offset
#print axioms tangent
#print axioms swapMiddle
#print axioms tile
#print axioms areaUnits
#print axioms join
#print axioms split
#print axioms horizontal
#print axioms vertical
#print axioms capacityPositive
#print axioms empty
#print axioms leaf
#print axioms zeroGap
#print axioms safeArea
#print axioms repairedArea
#print axioms subcriticalBox
#print axioms repairedBox
#print axioms minimalRepair
#print axioms missing

end Tiles
