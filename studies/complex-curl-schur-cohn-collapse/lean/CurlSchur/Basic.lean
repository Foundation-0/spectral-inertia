/-
  Complex-curl Schur-Cohn collapse study.
  Pure Init only. Every proof below is built from definitional Int/Nat
  lemmas and rewrite steps so that `#print axioms` reports no axioms.
-/

namespace CurlSchur

/-! ### Nat helpers -/

theorem axNat_mul_assoc : ∀ a b c : Nat, a * b * c = a * (b * c)
  | a, b, 0 => by rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | a, b, Nat.succ k => by
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, axNat_mul_assoc a b k]

theorem axNat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← axNat_mul_assoc, Nat.mul_comm a b, axNat_mul_assoc]

theorem axNat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm a c, Nat.mul_comm b c]

theorem axNat_mul_sqd (p q t : Nat) : p * t * (q * t) = p * q * (t * t) := by
  rw [axNat_mul_assoc p t (q * t), ← axNat_mul_assoc t q t, Nat.mul_comm t q,
    axNat_mul_assoc q t t, ← axNat_mul_assoc]

theorem axNat_mul_swap_mid (p q y z : Nat) : p * y * (q * z) = p * q * (y * z) := by
  rw [axNat_mul_assoc p y (q * z), ← axNat_mul_assoc y q z, Nat.mul_comm y q,
    axNat_mul_assoc q y z, ← axNat_mul_assoc]

theorem axNat_sub_zero (n : Nat) : n - 0 = n := rfl

theorem axNat_sub_succ (n k : Nat) : n - Nat.succ k = (n - k).pred := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show (n - Nat.succ k).pred = (n - Nat.succ k).pred
      rfl

theorem axNat_sub_eq_zero_of_le : ∀ {n m : Nat}, n ≤ m → n - m = 0 := by
  intro n m h
  induction h with
  | refl => exact Nat.sub_self n
  | step h ih =>
      rw [axNat_sub_succ, ih]; rfl

theorem axNat_sub_sub (n m k : Nat) : n - m - k = n - (m + k) := by
  induction k with
  | zero => rw [axNat_sub_zero, Nat.add_zero]
  | succ k ih =>
      show n - m - Nat.succ k = n - Nat.succ (m + k)
      rw [axNat_sub_succ, axNat_sub_succ, ih]

theorem axNat_add_sub_assoc : ∀ (k n m : Nat), k ≤ m → n + m - k = n + (m - k)
  | 0, n, m, _ => by rw [axNat_sub_zero, axNat_sub_zero]
  | Nat.succ k, n, Nat.succ m', h => by
      have h' : k ≤ m' := Nat.le_of_succ_le_succ h
      have ih := axNat_add_sub_assoc k n m' h'
      rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      exact ih
  | Nat.succ _, _, 0, h => by cases h

theorem axNat_add_sub_cancel : ∀ (n m : Nat), n + m - m = n
  | n, 0 => rfl
  | n, Nat.succ m => by
      rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
      exact axNat_add_sub_cancel n m

theorem axNat_add_sub_cancel_left (n m : Nat) : n + m - n = m := by
  rw [Nat.add_comm n m, axNat_add_sub_cancel]

theorem axNat_sub_add_cancel {m n : Nat} (h : m ≤ n) : n - m + m = n := by
  rw [Nat.add_comm (n - m) m, ← axNat_add_sub_assoc m m n h, axNat_add_sub_cancel_left]

theorem axNat_add_sub_add_left (k n m : Nat) : k + n - (k + m) = n - m := by
  rw [← axNat_sub_sub, axNat_add_sub_cancel_left]

theorem axNat_add_sub_add_right (n k m : Nat) : n + k - (m + k) = n - m := by
  rw [Nat.add_comm m k, ← axNat_sub_sub, axNat_add_sub_cancel]

theorem axNat_sub_add_comm {n m k : Nat} (h : k ≤ n) : n + m - k = n - k + m := by
  rw [Nat.add_comm n m, axNat_add_sub_assoc k m n h, Nat.add_comm m (n - k)]

theorem axNat_sub_pos_of_lt : ∀ {m n : Nat}, m < n → 0 < n - m
  | _, 0, h => by cases h
  | 0, Nat.succ n, _ => Nat.succ_pos n
  | Nat.succ m, Nat.succ n, h => by
      rw [Nat.succ_sub_succ_eq_sub]
      exact axNat_sub_pos_of_lt (Nat.le_of_succ_le_succ h)

theorem axNat_mul_le_mul_left {m k : Nat} (h : m ≤ k) (n : Nat) : n * m ≤ n * k := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.zero_le 0
  | succ n ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact Nat.add_le_add ih h

theorem axNat_mul_sub_left_distrib (n m k : Nat) : n * (m - k) = n * m - n * k := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, axNat_sub_zero]
  | succ n ih =>
      rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, ih]
      by_cases h : k ≤ m
      · rw [← axNat_sub_sub, axNat_sub_add_comm (n := n * m) (m := m) (k := n * k)
          (axNat_mul_le_mul_left h n), axNat_add_sub_assoc k (n * m - n * k) m h]
      · have hle : m ≤ k := Nat.le_of_not_ge h
        have h1 : n * m ≤ n * k := axNat_mul_le_mul_left hle n
        have h4 : n * m + m ≤ n * k + k := Nat.add_le_add h1 hle
        rw [axNat_sub_eq_zero_of_le h1, axNat_sub_eq_zero_of_le hle, Nat.zero_add,
          axNat_sub_eq_zero_of_le h4]

theorem axNat_lt_sub_of_add_lt : ∀ (m n k : Nat), m + n < k → m < k - n
  | m, n, 0, h => by cases h
  | m, 0, Nat.succ k, h => h
  | m, Nat.succ n, Nat.succ k, h => by
      rw [Nat.succ_sub_succ_eq_sub]
      exact axNat_lt_sub_of_add_lt m n k (Nat.le_of_succ_le_succ h)

theorem axNat_sub_add_cancel_aux : ∀ (m n k : Nat), n ≤ k → k ≤ m + n → m - (k - n) = (m + n) - k
  | m, 0, k, _, _ => by rw [Nat.add_zero, axNat_sub_zero]
  | m, Nat.succ n, 0, h, _ => by cases h
  | m, Nat.succ n, Nat.succ k, h, h2 => by
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, Nat.succ_sub_succ_eq_sub]
      exact axNat_sub_add_cancel_aux m n k (Nat.le_of_succ_le_succ h)
        (Nat.le_of_succ_le_succ h2)

theorem axNat_sub_add_sub_eq : ∀ (a b c d : Nat), b ≤ a → d ≤ c → (a + c) - (b + d) = (a - b) + (c - d)
  | a, 0, c, d, _, h2 => by
      rw [Nat.zero_add, axNat_sub_zero, axNat_add_sub_assoc d a c h2]
  | 0, Nat.succ b, c, d, h, _ => by cases h
  | Nat.succ a, Nat.succ b, c, d, h, h2 => by
      rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      exact axNat_sub_add_sub_eq a b c d (Nat.le_of_succ_le_succ h) h2

theorem axNat_sub_sub_sub_eq : ∀ (a b c d : Nat), b ≤ a → c ≤ d → (d - c) - (a - b) = (b + d) - (a + c)
  | a, 0, c, d, _, _ => by
      rw [Nat.zero_add, axNat_sub_zero, axNat_sub_sub, Nat.add_comm c a]
  | 0, Nat.succ b, c, d, h, _ => by cases h
  | Nat.succ a, Nat.succ b, c, d, h, h2 => by
      rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      exact axNat_sub_sub_sub_eq a b c d (Nat.le_of_succ_le_succ h) h2

theorem axNat_pred_add_succ : ∀ {x y : Nat}, 0 < x → 0 < y → (x + y).pred = (x.pred + y.pred).succ
  | Nat.succ x, Nat.succ y, _, _ => by rw [Nat.add_succ, Nat.succ_add]; rfl
  | 0, _, h, _ => by cases h
  | Nat.succ _, 0, _, h => by cases h

/-! ### Int basics -/

theorem ax_add_comm : ∀ a b : Int, a + b = b + a
  | Int.ofNat n, Int.ofNat m => by
      show ((n : Int) + (m : Int)) = ((m : Int) + (n : Int))
      rw [← Int.natCast_add, ← Int.natCast_add, Nat.add_comm]
  | Int.ofNat _, Int.negSucc _ => rfl
  | Int.negSucc _, Int.ofNat _ => rfl
  | Int.negSucc m, Int.negSucc n => by
      rw [Int.negSucc_add_negSucc, Int.negSucc_add_negSucc, Nat.add_comm m n]

theorem ax_zero_add : ∀ a : Int, 0 + a = a
  | Int.ofNat n => by
      show (((0 : Nat) : Int) + (n : Int)) = (n : Int)
      rw [← Int.natCast_add, Nat.zero_add]
  | Int.negSucc n => by
      show (((0 : Nat) : Int) + Int.negSucc n) = Int.negSucc n
      rw [Int.ofNat_add_negSucc, ← Int.negOfNat_eq_subNatNat_zero]; rfl

theorem ax_zero_mul : ∀ a : Int, 0 * a = 0
  | Int.ofNat n => by
      show (((0 : Nat) : Int) * (n : Int)) = ((0 : Nat) : Int)
      rw [← Int.natCast_mul, Nat.zero_mul, Int.natCast_zero]
  | Int.negSucc n => by
      show (((0 : Nat) : Int) * Int.negSucc n) = ((0 : Nat) : Int)
      rw [Int.ofNat_mul_negSucc, Nat.zero_mul, Int.natCast_zero]; rfl

theorem ax_mul_comm : ∀ a b : Int, a * b = b * a
  | Int.ofNat n, Int.ofNat m => by
      show ((n : Int) * (m : Int)) = ((m : Int) * (n : Int))
      rw [← Int.natCast_mul, ← Int.natCast_mul, Nat.mul_comm]
  | Int.ofNat m, Int.negSucc n => by
      show ((m : Int) * Int.negSucc n) = (Int.negSucc n * (m : Int))
      rw [Int.ofNat_mul_negSucc, Int.negSucc_mul_ofNat, Nat.mul_comm m n.succ]
  | Int.negSucc m, Int.ofNat n => by
      show (Int.negSucc m * (n : Int)) = ((n : Int) * Int.negSucc m)
      rw [Int.negSucc_mul_ofNat, Int.ofNat_mul_negSucc, Nat.mul_comm m.succ n]
  | Int.negSucc m, Int.negSucc n => by
      rw [Int.negSucc_mul_negSucc, Int.negSucc_mul_negSucc, ← Int.natCast_mul,
        ← Int.natCast_mul, Nat.mul_comm m.succ n.succ]

theorem ax_mul_one (a : Int) : a * 1 = a := by
  rw [ax_mul_comm a 1, Int.one_mul]

theorem ax_sub_zero : ∀ a : Int, a - 0 = a
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

theorem ax_subNatNat_of_le {m n : Nat} (h : n ≤ m) :
    Int.subNatNat m n = ((m - n : Nat) : Int) := by
  show (match n - m with
    | 0 => ((m - n : Nat) : Int)
    | Nat.succ k => Int.negSucc k) = ((m - n : Nat) : Int)
  rw [axNat_sub_eq_zero_of_le h]

theorem ax_subNatNat_of_lt {m n : Nat} (h : m < n) :
    Int.subNatNat m n = Int.negSucc (n - m).pred := by
  have hpos : 0 < n - m := axNat_sub_pos_of_lt h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := n - m) (fun h0 => by
    rw [h0] at hpos; cases hpos)
  show (match n - m with
    | 0 => ((m - n : Nat) : Int)
    | Nat.succ k => Int.negSucc k) = Int.negSucc (n - m).pred
  rw [hk]; rfl

theorem ax_subNatNat_self (n : Nat) : Int.subNatNat n n = 0 := by
  rw [ax_subNatNat_of_le (Nat.le_refl n), Nat.sub_self, Int.natCast_zero]

theorem ax_add_left_neg : ∀ a : Int, -a + a = 0
  | Int.ofNat 0 => rfl
  | Int.ofNat (Nat.succ m) => by
      show (-((m.succ : Int)) + (m.succ : Int)) = 0
      rw [Int.neg_ofNat_succ, Int.negSucc_add_ofNat, ax_subNatNat_self]
  | Int.negSucc m => by
      rw [Int.neg_negSucc, Int.ofNat_add_negSucc, ax_subNatNat_self]

theorem ax_add_right_neg (a : Int) : a + -a = 0 := by
  rw [ax_add_comm a (-a), ax_add_left_neg]

theorem axNat_sub_add_add_cancel : ∀ (b c d : Nat), c ≤ d → (d - c) + (b + c) = b + d
  | 0, c, d, h => by rw [Nat.zero_add, axNat_sub_add_cancel h, Nat.zero_add]
  | Nat.succ b, c, d, h => by
      rw [Nat.succ_add, Nat.add_succ, axNat_sub_add_add_cancel b c d h, Nat.succ_add]

theorem axNat_pred_sub : ∀ {X Y : Nat}, 0 < Y → Y ≤ X → X.pred - Y.pred = X - Y
  | Nat.succ X, Nat.succ Y, _, _ => by rw [Nat.succ_sub_succ_eq_sub]; exact rfl
  | 0, Nat.succ Y, _, h => by cases h
  | _, 0, h, _ => by cases h

theorem axNat_sub_sub_cancel : ∀ (x y k : Nat), k ≤ y → y ≤ x → (x - k) - (y - k) = x - y
  | 0, y, k, h1, h2 => by
      cases h2; cases h1
      rfl
  | Nat.succ x, 0, k, h1, _ => by
      cases h1
      rw [Nat.zero_sub, axNat_sub_zero, axNat_sub_zero]
  | Nat.succ x, Nat.succ y, 0, _, _ => by
      rw [axNat_sub_zero, axNat_sub_zero]
  | Nat.succ x, Nat.succ y, Nat.succ k, h1, h2 => by
      rw [axNat_sub_succ, axNat_sub_succ, Nat.succ_sub_succ_eq_sub]
      cases k with
      | zero => rfl
      | succ k' =>
          have h1' : Nat.succ k' ≤ y := Nat.le_of_succ_le_succ h1
          have h2' : y ≤ x := Nat.le_of_succ_le_succ h2
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub,
            axNat_pred_sub (axNat_sub_pos_of_lt h1') (Nat.sub_le_sub_right h2' k'),
            axNat_sub_sub_cancel x y k' (Nat.le_trans (Nat.le_succ k') h1') h2']

theorem ax_subNatNat_add_of_le_lt (a b c d : Nat) (h1 : b ≤ a) (hlt : c < d) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  by_cases h3 : b + d ≤ a + c
  · have hle : d - c ≤ a - b := by
      have h := Nat.sub_le_sub_right h3 (b + c)
      rwa [axNat_add_sub_add_left, axNat_add_sub_add_right] at h
    have e : (a - b) - (d - c) = (a + c) - (b + d) := by
      rw [← axNat_add_sub_add_right a c b, ← axNat_add_sub_add_left b d c,
        axNat_sub_sub_cancel (a + c) (b + d) (b + c)
          (Nat.add_le_add (Nat.le_refl b) (Nat.le_of_lt hlt)) h3]
    rw [ax_subNatNat_of_le h1, ax_subNatNat_of_lt hlt, ax_add_comm, Int.negSucc_add_ofNat,
      Nat.succ_pred_eq_of_pos (axNat_sub_pos_of_lt hlt), ax_subNatNat_of_le hle,
      ax_subNatNat_of_le h3, e]
  · have hlt2 : a + c < b + d := Nat.lt_of_not_ge h3
    have hlt3 : a - b < d - c := by
      by_cases h4 : a - b < d - c
      · exact h4
      · exfalso
        apply h3
        have hle : d - c ≤ a - b := by
          by_cases hc : d - c ≤ a - b
          · exact hc
          · exact absurd (Nat.lt_of_not_ge hc) h4
        have hle2 := Nat.add_le_add hle (Nat.le_refl (b + c))
        have e2 : (a - b) + (b + c) = a + c := by
          rw [Nat.add_comm b c, axNat_sub_add_add_cancel c b a h1, Nat.add_comm c a]
        rwa [axNat_sub_add_add_cancel b c d (Nat.le_of_lt hlt), e2] at hle2
    rw [ax_subNatNat_of_le h1, ax_subNatNat_of_lt hlt, ax_add_comm, Int.negSucc_add_ofNat,
      Nat.succ_pred_eq_of_pos (axNat_sub_pos_of_lt hlt), ax_subNatNat_of_lt hlt3,
      ax_subNatNat_of_lt hlt2, axNat_sub_sub_sub_eq a b c d h1 (Nat.le_of_lt hlt)]

theorem ax_subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  by_cases h1 : b ≤ a
  · by_cases h2 : d ≤ c
    · rw [ax_subNatNat_of_le h1, ax_subNatNat_of_le h2, ← Int.natCast_add,
        ax_subNatNat_of_le (Nat.add_le_add h1 h2), axNat_sub_add_sub_eq a b c d h1 h2]
    · exact ax_subNatNat_add_of_le_lt a b c d h1 (Nat.lt_of_not_ge h2)
  · by_cases h2 : d ≤ c
    · rw [ax_add_comm, ax_subNatNat_add_of_le_lt c d a b h2 (Nat.lt_of_not_ge h1),
        Nat.add_comm c a, Nat.add_comm d b]
    · have h1lt : a < b := Nat.lt_of_not_ge h1
      have h2lt : c < d := Nat.lt_of_not_ge h2
      rw [ax_subNatNat_of_lt h1lt, ax_subNatNat_of_lt h2lt, Int.negSucc_add_negSucc,
        ax_subNatNat_of_lt (Nat.add_lt_add h1lt h2lt),
        ← axNat_pred_add_succ (axNat_sub_pos_of_lt h1lt) (axNat_sub_pos_of_lt h2lt),
        axNat_sub_add_sub_eq b a d c (Nat.le_of_lt h1lt) (Nat.le_of_lt h2lt)]

theorem ax_ofNat_add_subNatNat (m n k : Nat) :
    (m : Int) + Int.subNatNat n k = Int.subNatNat (m + n) k := by
  by_cases h : k ≤ n
  · rw [ax_subNatNat_of_le h, ax_subNatNat_of_le (Nat.le_trans h (Nat.le_add_left n m)),
      ← Int.natCast_add, axNat_add_sub_assoc k m n h]
  · have hlt : n < k := Nat.lt_of_not_ge h
    rw [ax_subNatNat_of_lt hlt, Int.ofNat_add_negSucc,
      Nat.succ_pred_eq_of_pos (axNat_sub_pos_of_lt hlt)]
    by_cases h2 : k ≤ m + n
    · have hle : k - n ≤ m := by
        have hh := Nat.sub_le_sub_right h2 n
        rwa [axNat_add_sub_cancel] at hh
      rw [ax_subNatNat_of_le h2, ax_subNatNat_of_le hle,
        axNat_sub_add_cancel_aux m n k (Nat.le_of_lt hlt) h2]
    · have hlt2 : m + n < k := Nat.lt_of_not_ge h2
      have hlt3 : m < k - n := axNat_lt_sub_of_add_lt m n k hlt2
      rw [ax_subNatNat_of_lt hlt3, ax_subNatNat_of_lt hlt2, axNat_sub_sub, Nat.add_comm n m]

theorem ax_negSucc_add_subNatNat (m n k : Nat) :
    Int.negSucc m + Int.subNatNat n k = Int.subNatNat n (k + Nat.succ m) := by
  have e : Int.negSucc m = Int.subNatNat 0 (Nat.succ m) := by
    rw [← Int.negOfNat_eq_subNatNat_zero]; rfl
  rw [e, ax_subNatNat_add, Nat.zero_add, Nat.add_succ, Nat.succ_add, Nat.add_comm m k]

theorem ax_add_assoc : ∀ a b c : Int, a + b + c = a + (b + c)
  | Int.ofNat m, Int.ofNat n, Int.ofNat k => by
      show ((m : Int) + (n : Int)) + (k : Int) = (m : Int) + ((n : Int) + (k : Int))
      rw [← Int.natCast_add, ← Int.natCast_add, ← Int.natCast_add, Nat.add_assoc, ← Int.natCast_add]
  | Int.ofNat m, Int.ofNat n, Int.negSucc k => by
      show (((m : Int) + (n : Int)) + Int.negSucc k) = ((m : Int) + ((n : Int) + Int.negSucc k))
      rw [← Int.natCast_add, Int.ofNat_add_negSucc, Int.ofNat_add_negSucc, ax_ofNat_add_subNatNat]
  | Int.ofNat m, Int.negSucc n, Int.ofNat k => by
      show (((m : Int) + Int.negSucc n) + (k : Int)) = ((m : Int) + (Int.negSucc n + (k : Int)))
      rw [Int.ofNat_add_negSucc, ax_add_comm (Int.subNatNat m (Nat.succ n)) ((k : Int)),
        ax_ofNat_add_subNatNat, Int.negSucc_add_ofNat, ax_ofNat_add_subNatNat, Nat.add_comm k m]
  | Int.negSucc m, Int.ofNat n, Int.ofNat k => by
      show ((Int.negSucc m + (n : Int)) + (k : Int)) = (Int.negSucc m + ((n : Int) + (k : Int)))
      rw [Int.negSucc_add_ofNat, ax_add_comm (Int.subNatNat n (Nat.succ m)) ((k : Int)),
        ax_ofNat_add_subNatNat, ← Int.natCast_add, Int.negSucc_add_ofNat, Nat.add_comm k n]
  | Int.ofNat m, Int.negSucc n, Int.negSucc k => by
      show (((m : Int) + Int.negSucc n) + Int.negSucc k) =
        ((m : Int) + (Int.negSucc n + Int.negSucc k))
      rw [Int.ofNat_add_negSucc, ax_add_comm (Int.subNatNat m (Nat.succ n)) (Int.negSucc k),
        ax_negSucc_add_subNatNat, Int.negSucc_add_negSucc, Int.ofNat_add_negSucc,
        Nat.add_succ, Nat.succ_add]
  | Int.negSucc m, Int.ofNat n, Int.negSucc k => by
      show ((Int.negSucc m + (n : Int)) + Int.negSucc k) =
        (Int.negSucc m + ((n : Int) + Int.negSucc k))
      rw [Int.negSucc_add_ofNat, ax_add_comm (Int.subNatNat n (Nat.succ m)) (Int.negSucc k),
        ax_negSucc_add_subNatNat, Int.ofNat_add_negSucc, ax_negSucc_add_subNatNat,
        Nat.add_comm (Nat.succ m) (Nat.succ k)]
  | Int.negSucc m, Int.negSucc n, Int.ofNat k => by
      show ((Int.negSucc m + Int.negSucc n) + (k : Int)) =
        (Int.negSucc m + (Int.negSucc n + (k : Int)))
      rw [Int.negSucc_add_negSucc, Int.negSucc_add_ofNat, Int.negSucc_add_ofNat,
        ax_negSucc_add_subNatNat, Nat.add_succ, Nat.succ_add, Nat.add_comm m n]
  | Int.negSucc m, Int.negSucc n, Int.negSucc k => by
      rw [Int.negSucc_add_negSucc, Int.negSucc_add_negSucc, Int.negSucc_add_negSucc,
        Int.negSucc_add_negSucc, Nat.succ_add, Nat.add_assoc]; rfl

theorem ax_neg_eq_of_add_eq_zero {a b : Int} (h : a + b = 0) : -a = b := by
  rw [← Int.add_zero (-a), ← h, ← ax_add_assoc, ax_add_left_neg, ax_zero_add]

theorem ax_neg_add (a b : Int) : -(a + b) = -a + -b := by
  apply ax_neg_eq_of_add_eq_zero
  rw [ax_add_assoc, ax_add_comm b (-a + -b), ← ax_add_assoc a (-a + -b) b,
    ← ax_add_assoc a (-a) (-b), ax_add_right_neg a, ax_zero_add, ax_add_left_neg]

theorem ax_neg_add_rev (a b : Int) : -a + -b = -(a + b) := (ax_neg_add a b).symm

theorem ax_neg_natCast : ∀ n : Nat, -((n : Int)) = Int.negOfNat n
  | 0 => rfl
  | Nat.succ n => Int.neg_ofNat_succ n

theorem ax_ofNat_add_negOfNat : ∀ a b : Nat, (a : Int) + Int.negOfNat b = Int.subNatNat a b
  | a, 0 => by
      show ((a : Int) + ((0 : Nat) : Int)) = Int.subNatNat a 0
      rw [← Int.natCast_add, Nat.add_zero, ax_subNatNat_of_le (Nat.zero_le a), axNat_sub_zero]
  | a, Nat.succ b => Int.ofNat_add_negSucc a b

/-! ### Int multiplication helpers -/

theorem ax_negOfNat_mul_ofNat : ∀ m n : Nat, Int.negOfNat m * (n : Int) = Int.negOfNat (m * n)
  | 0, n => by
      show (((0 : Nat) : Int) * (n : Int)) = Int.negOfNat (0 * n)
      rw [← Int.natCast_mul, Nat.zero_mul]; rfl
  | Nat.succ m, n => by
      show (Int.negSucc m * (n : Int)) = Int.negOfNat (Nat.succ m * n)
      rw [Int.negSucc_mul_ofNat, ax_neg_natCast]

theorem ax_negSucc_mul_negOfNat : ∀ m n : Nat,
    Int.negSucc m * Int.negOfNat n = ((Nat.succ m * n : Nat) : Int)
  | m, 0 => by
      show (Int.negSucc m * ((0 : Nat) : Int)) = ((Nat.succ m * 0 : Nat) : Int)
      rw [Int.negSucc_mul_ofNat, Nat.mul_zero, Int.natCast_zero]; rfl
  | m, Nat.succ n => by
      show (Int.negSucc m * Int.negSucc n) = ((Nat.succ m * Nat.succ n : Nat) : Int)
      rw [Int.negSucc_mul_negSucc, ← Int.natCast_mul]

theorem ax_negOfNat_mul_negSucc : ∀ m n : Nat,
    Int.negOfNat m * Int.negSucc n = ((m * Nat.succ n : Nat) : Int)
  | 0, n => by
      show (((0 : Nat) : Int) * Int.negSucc n) = ((0 * Nat.succ n : Nat) : Int)
      rw [Int.ofNat_mul_negSucc, Nat.zero_mul, Int.natCast_zero]; rfl
  | Nat.succ m, n => by
      show (Int.negSucc m * Int.negSucc n) = ((Nat.succ m * Nat.succ n : Nat) : Int)
      rw [Int.negSucc_mul_negSucc, ← Int.natCast_mul]

theorem ax_negOfNat_pred : ∀ {x : Nat}, 0 < x → Int.negOfNat x = Int.negSucc x.pred
  | Nat.succ _, _ => rfl

theorem ax_mul_assoc : ∀ a b c : Int, a * b * c = a * (b * c)
  | Int.ofNat m, Int.ofNat n, Int.ofNat k => by
      show (((m : Int) * (n : Int)) * (k : Int)) = ((m : Int) * ((n : Int) * (k : Int)))
      rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, axNat_mul_assoc]
  | Int.ofNat m, Int.ofNat n, Int.negSucc k => by
      show (((m : Int) * (n : Int)) * Int.negSucc k) = ((m : Int) * ((n : Int) * Int.negSucc k))
      rw [← Int.natCast_mul, Int.ofNat_mul_negSucc, Int.ofNat_mul_negSucc, ax_neg_natCast,
        ax_neg_natCast, Int.ofNat_mul_negOfNat, axNat_mul_assoc]
  | Int.ofNat m, Int.negSucc n, Int.ofNat k => by
      show (((m : Int) * Int.negSucc n) * (k : Int)) = ((m : Int) * (Int.negSucc n * (k : Int)))
      rw [Int.ofNat_mul_negSucc, Int.negSucc_mul_ofNat, ax_neg_natCast, ax_negOfNat_mul_ofNat,
        ax_neg_natCast, Int.ofNat_mul_negOfNat, axNat_mul_assoc]
  | Int.ofNat m, Int.negSucc n, Int.negSucc k => by
      show (((m : Int) * Int.negSucc n) * Int.negSucc k) =
        ((m : Int) * (Int.negSucc n * Int.negSucc k))
      rw [Int.ofNat_mul_negSucc, Int.negSucc_mul_negSucc, ← Int.natCast_mul, ax_neg_natCast,
        ax_negOfNat_mul_negSucc, ← Int.natCast_mul, axNat_mul_assoc]
  | Int.negSucc m, Int.ofNat n, Int.ofNat k => by
      show ((Int.negSucc m * (n : Int)) * (k : Int)) = (Int.negSucc m * ((n : Int) * (k : Int)))
      rw [Int.negSucc_mul_ofNat, ← Int.natCast_mul, ax_neg_natCast, ax_negOfNat_mul_ofNat,
        Int.negSucc_mul_ofNat, ax_neg_natCast, axNat_mul_assoc]
  | Int.negSucc m, Int.ofNat n, Int.negSucc k => by
      show ((Int.negSucc m * (n : Int)) * Int.negSucc k) =
        (Int.negSucc m * ((n : Int) * Int.negSucc k))
      rw [Int.negSucc_mul_ofNat, Int.ofNat_mul_negSucc, ax_neg_natCast, ax_negOfNat_mul_negSucc,
        ax_neg_natCast, ax_negSucc_mul_negOfNat, axNat_mul_assoc]
  | Int.negSucc m, Int.negSucc n, Int.ofNat k => by
      show ((Int.negSucc m * Int.negSucc n) * (k : Int)) =
        (Int.negSucc m * (Int.negSucc n * (k : Int)))
      rw [Int.negSucc_mul_negSucc, Int.negSucc_mul_ofNat, ← Int.natCast_mul, ← Int.natCast_mul,
        ax_neg_natCast, ax_negSucc_mul_negOfNat, axNat_mul_assoc]
  | Int.negSucc m, Int.negSucc n, Int.negSucc k => by
      show (((Int.negSucc m * Int.negSucc n)) * Int.negSucc k) =
        (Int.negSucc m * (Int.negSucc n * Int.negSucc k))
      rw [Int.negSucc_mul_negSucc, ← Int.natCast_mul, Int.ofNat_mul_negSucc,
        Int.negSucc_mul_negSucc, ← Int.natCast_mul, Int.negSucc_mul_ofNat, axNat_mul_assoc]

theorem ax_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← ax_add_assoc, ax_add_comm a b, ax_add_assoc]

theorem ax_add_right_comm (a b c : Int) : a + b + c = a + c + b := by
  rw [ax_add_assoc, ax_add_comm b c, ← ax_add_assoc]

theorem ax_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← ax_mul_assoc, ax_mul_comm a b, ax_mul_assoc]

theorem ax_mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [ax_mul_assoc, ax_mul_assoc, ax_mul_comm b c]

theorem ax_ofNat_mul_subNatNat (m n k : Nat) :
    (m : Int) * Int.subNatNat n k = Int.subNatNat (m * n) (m * k) := by
  by_cases h : k ≤ n
  · rw [ax_subNatNat_of_le h, ax_subNatNat_of_le (axNat_mul_le_mul_left h m),
      ← Int.natCast_mul, axNat_mul_sub_left_distrib]
  · have hlt : n < k := Nat.lt_of_not_ge h
    by_cases hm : m = 0
    · rw [hm]
      show (((0 : Nat) : Int) * Int.subNatNat n k) = Int.subNatNat (0 * n) (0 * k)
      rw [Int.natCast_zero, ax_zero_mul, Nat.zero_mul, Nat.zero_mul,
        ax_subNatNat_of_le (Nat.le_refl 0), Nat.sub_self, Int.natCast_zero]
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hlt2 : Nat.succ m' * n < Nat.succ m' * k :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos m')
      have hpos : 0 < Nat.succ m' * (k - n) :=
        Nat.mul_pos (Nat.succ_pos m') (axNat_sub_pos_of_lt hlt)
      rw [ax_subNatNat_of_lt hlt, Int.ofNat_mul_negSucc,
        Nat.succ_pred_eq_of_pos (axNat_sub_pos_of_lt hlt), ax_subNatNat_of_lt hlt2,
        ← axNat_mul_sub_left_distrib, ax_neg_natCast, ax_negOfNat_pred hpos]

theorem ax_negSucc_mul_subNatNat (m n k : Nat) :
    Int.negSucc m * Int.subNatNat n k = Int.subNatNat (Nat.succ m * k) (Nat.succ m * n) := by
  by_cases h : k ≤ n
  · by_cases hkn : k = n
    · rw [hkn, ax_subNatNat_self, Int.mul_zero, ax_subNatNat_self]
    · have hlt : k < n := Nat.lt_of_le_of_ne h hkn
      have hlt2 : Nat.succ m * k < Nat.succ m * n :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos m)
      have hpos : 0 < Nat.succ m * (n - k) :=
        Nat.mul_pos (Nat.succ_pos m) (axNat_sub_pos_of_lt hlt)
      rw [ax_subNatNat_of_le h, Int.negSucc_mul_ofNat, ax_subNatNat_of_lt hlt2,
        ← axNat_mul_sub_left_distrib, ax_neg_natCast, ax_negOfNat_pred hpos]
  · have hlt : n < k := Nat.lt_of_not_ge h
    have hle2 : Nat.succ m * n ≤ Nat.succ m * k :=
      axNat_mul_le_mul_left (Nat.le_of_lt hlt) (Nat.succ m)
    rw [ax_subNatNat_of_lt hlt, Int.negSucc_mul_negSucc,
      Nat.succ_pred_eq_of_pos (axNat_sub_pos_of_lt hlt), ← Int.natCast_mul,
      ax_subNatNat_of_le hle2, ← axNat_mul_sub_left_distrib]

theorem ax_mul_add : ∀ a b c : Int, a * (b + c) = a * b + a * c
  | Int.ofNat m, Int.ofNat n, Int.ofNat k => by
      show ((m : Int) * ((n : Int) + (k : Int))) = (((m : Int) * (n : Int)) + ((m : Int) * (k : Int)))
      rw [← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul,
        ← Int.natCast_add, Nat.mul_add]
  | Int.ofNat m, Int.ofNat n, Int.negSucc k => by
      show ((m : Int) * ((n : Int) + Int.negSucc k)) =
        (((m : Int) * (n : Int)) + ((m : Int) * Int.negSucc k))
      rw [Int.ofNat_add_negSucc, ax_ofNat_mul_subNatNat, ← Int.natCast_mul,
        Int.ofNat_mul_negSucc, ax_neg_natCast, ax_ofNat_add_negOfNat]
  | Int.ofNat m, Int.negSucc n, Int.ofNat k => by
      show ((m : Int) * (Int.negSucc n + (k : Int))) =
        (((m : Int) * Int.negSucc n) + ((m : Int) * (k : Int)))
      rw [Int.negSucc_add_ofNat, ax_ofNat_mul_subNatNat, Int.ofNat_mul_negSucc, ← Int.natCast_mul,
        ax_add_comm (-(((m * Nat.succ n : Nat) : Int))) (((m * k : Nat) : Int)),
        ax_neg_natCast, ax_ofNat_add_negOfNat]
  | Int.ofNat m, Int.negSucc n, Int.negSucc k => by
      show ((m : Int) * (Int.negSucc n + Int.negSucc k)) =
        (((m : Int) * Int.negSucc n) + ((m : Int) * Int.negSucc k))
      rw [Int.negSucc_add_negSucc, Int.ofNat_mul_negSucc, Int.ofNat_mul_negSucc,
        Int.ofNat_mul_negSucc, ax_neg_add_rev, ← Int.natCast_add,
        show m * Nat.succ n + m * Nat.succ k = m * (n + k).succ.succ from by
          rw [← Nat.mul_add, show Nat.succ n + Nat.succ k = (n + k).succ.succ from by
            rw [Nat.add_succ, Nat.succ_add]]]
  | Int.negSucc m, Int.ofNat n, Int.ofNat k => by
      show ((Int.negSucc m) * ((n : Int) + (k : Int))) =
        (((Int.negSucc m) * (n : Int)) + ((Int.negSucc m) * (k : Int)))
      rw [← Int.natCast_add, Int.negSucc_mul_ofNat, Int.negSucc_mul_ofNat, Int.negSucc_mul_ofNat,
        ax_neg_add_rev, ← Int.natCast_add, ← Nat.mul_add]
  | Int.negSucc m, Int.ofNat n, Int.negSucc k => by
      show ((Int.negSucc m) * ((n : Int) + Int.negSucc k)) =
        (((Int.negSucc m) * (n : Int)) + ((Int.negSucc m) * Int.negSucc k))
      rw [Int.ofNat_add_negSucc, ax_negSucc_mul_subNatNat, Int.negSucc_mul_ofNat,
        Int.negSucc_mul_negSucc, ← Int.natCast_mul,
        ax_add_comm (-(((Nat.succ m * n : Nat) : Int))) (((Nat.succ m * Nat.succ k : Nat) : Int)),
        ax_neg_natCast, ax_ofNat_add_negOfNat]
  | Int.negSucc m, Int.negSucc n, Int.ofNat k => by
      show ((Int.negSucc m) * (Int.negSucc n + (k : Int))) =
        (((Int.negSucc m) * Int.negSucc n) + ((Int.negSucc m) * (k : Int)))
      rw [Int.negSucc_add_ofNat, ax_negSucc_mul_subNatNat, Int.negSucc_mul_negSucc,
        Int.negSucc_mul_ofNat, ← Int.natCast_mul, ax_neg_natCast, ax_ofNat_add_negOfNat]
  | Int.negSucc m, Int.negSucc n, Int.negSucc k => by
      show ((Int.negSucc m) * (Int.negSucc n + Int.negSucc k)) =
        (((Int.negSucc m) * Int.negSucc n) + ((Int.negSucc m) * Int.negSucc k))
      rw [Int.negSucc_add_negSucc, Int.negSucc_mul_negSucc, Int.negSucc_mul_negSucc,
        Int.negSucc_mul_negSucc, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul,
        ← Int.natCast_add, ← Nat.mul_add,
        show (n + k).succ.succ = Nat.succ n + Nat.succ k from by
          rw [Nat.add_succ, Nat.succ_add]]

theorem ax_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [ax_mul_comm (a + b) c, ax_mul_add, ax_mul_comm c a, ax_mul_comm c b]

theorem ax_neg_mul_eq (a b : Int) : -(a * b) = -a * b := by
  apply ax_neg_eq_of_add_eq_zero
  rw [← ax_add_mul a (-a) b, ax_add_right_neg a, ax_zero_mul]

theorem ax_neg_mul (a b : Int) : -a * b = -(a * b) := (ax_neg_mul_eq a b).symm

theorem ax_mul_neg_eq (a b : Int) : -(a * b) = a * -b := by
  apply ax_neg_eq_of_add_eq_zero
  rw [← ax_mul_add a b (-b), ax_add_right_neg b, Int.mul_zero]

theorem ax_mul_neg (a b : Int) : a * -b = -(a * b) := (ax_mul_neg_eq a b).symm

theorem ax_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_mul_add, ax_mul_neg_eq]

theorem ax_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_add_mul, ax_neg_mul_eq]

theorem ax_two_mul (a : Int) : 2 * a = a + a := by
  rw [show (2 : Int) = (1 : Int) + 1 from rfl, ax_add_mul, Int.one_mul]

theorem ax_mul_two (a : Int) : a * 2 = a + a := by
  rw [ax_mul_comm a 2, ax_two_mul]

theorem axNat_pow_two (n : Nat) : n ^ 2 = n * n := by
  rw [show (2:Nat) = 1+1 from rfl, Nat.pow_succ, show (1:Nat) = 0+1 from rfl, Nat.pow_succ,
    Nat.pow_zero, Nat.one_mul]

theorem ax_pow_two (a : Int) : a ^ 2 = a * a := by
  cases a with
  | ofNat n =>
      show (((n : Nat) : Int)) ^ 2 = (((n : Nat) : Int)) * (((n : Nat) : Int))
      rw [← Int.natCast_pow, axNat_pow_two, Int.natCast_mul]
  | negSucc n =>
      show (Int.negSucc n) ^ 2 = Int.negSucc n * Int.negSucc n
      rw [Int.negSucc_pow]
      show (((Nat.succ n) ^ 2 : Nat) : Int) = Int.negSucc n * Int.negSucc n
      rw [axNat_pow_two, Int.natCast_mul, Int.negSucc_mul_negSucc]

/-! ### Int order helpers -/

theorem ax_le_def {a b : Int} : a ≤ b ↔ Int.NonNeg (b - a) := Iff.rfl

theorem ax_lt_def {a b : Int} : a < b ↔ Int.NonNeg (b - (a + 1)) := Iff.rfl

theorem ax_ofNat_nonneg (n : Nat) : (0 : Int) ≤ ((n : Int)) := Int.NonNeg.mk n

theorem ax_exists_nat_of_nonneg {a : Int} (h : Int.NonNeg a) : ∃ n : Nat, a = ((n : Int)) := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

theorem ax_exists_nat_of_nonneg_of_le {a : Int} (h : 0 ≤ a) : ∃ n : Nat, a = ((n : Int)) := by
  have h2 : Int.NonNeg a := by
    rw [← ax_sub_zero a]; exact h
  cases h2 with
  | mk n => exact ⟨n, rfl⟩

theorem ax_zero_sub (a : Int) : 0 - a = -a := by
  rw [Int.sub_eq_add_neg, ax_zero_add]

theorem ax_neg_neg : ∀ a : Int, -(-a) = a
  | Int.ofNat n => by
      cases n <;> rfl
  | Int.negSucc n => by
      rw [Int.neg_negSucc, show (((n + 1 : Nat) : Int)) = ((Nat.succ n : Int)) from rfl,
        Int.neg_ofNat_succ]

theorem ax_ofNat_sub_ofNat : ∀ n m : Nat, ((n : Int) - (m : Int)) = Int.subNatNat n m
  | 0, 0 => rfl
  | 0, Nat.succ m => rfl
  | Nat.succ n, 0 => by
      rw [ax_subNatNat_of_le (Nat.zero_le _), axNat_sub_zero, Int.natCast_zero, ax_sub_zero]
  | Nat.succ n, Nat.succ m => rfl

theorem ax_add_sub_one_cancel (a : Int) : a + 1 - 1 = a := by
  rw [Int.sub_eq_add_neg, ax_add_assoc, ax_add_right_neg, Int.add_zero]

theorem ax_pos_ofNat_succ (n : Nat) : (0 : Int) < ((n + 1 : Nat) : Int) := by
  rw [Int.natCast_add_one]
  show Int.NonNeg (((n : Int)) + 1 - 1)
  rw [ax_add_sub_one_cancel]
  exact Int.NonNeg.mk n

theorem ax_sub_add_one (a : Int) : a - 1 + 1 = a := by
  rw [Int.sub_eq_add_neg, ax_add_assoc, ax_add_left_neg, Int.add_zero]

theorem ax_exists_succ_of_pos {a : Int} (h : 0 < a) : ∃ n : Nat, a = ((n + 1 : Nat) : Int) := by
  have h2 : Int.NonNeg (a - 1) := h
  obtain ⟨n, hn⟩ := ax_exists_nat_of_nonneg h2
  refine ⟨n, ?_⟩
  rw [← ax_sub_add_one a, hn, ← Int.natCast_add_one]

theorem ax_nonneg_of_pos {a : Int} (h : 0 < a) : 0 ≤ a := by
  obtain ⟨n, rfl⟩ := ax_exists_succ_of_pos h
  exact ax_ofNat_nonneg _

theorem ax_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨n, rfl⟩ := ax_exists_nat_of_nonneg_of_le ha
  obtain ⟨m, rfl⟩ := ax_exists_nat_of_nonneg_of_le hb
  rw [← Int.natCast_add]
  exact ax_ofNat_nonneg _

theorem ax_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨n, rfl⟩ := ax_exists_nat_of_nonneg_of_le ha
  obtain ⟨m, rfl⟩ := ax_exists_nat_of_nonneg_of_le hb
  rw [← Int.natCast_mul]
  exact ax_ofNat_nonneg _

theorem ax_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
      show (0 : Int) ≤ ((n : Int) * (n : Int))
      rw [← Int.natCast_mul]
      exact ax_ofNat_nonneg _
  | negSucc n =>
      show (0 : Int) ≤ (Int.negSucc n * Int.negSucc n)
      rw [Int.negSucc_mul_negSucc, ← Int.natCast_mul]
      exact ax_ofNat_nonneg _

theorem axNat_succ_mul_succ (n m : Nat) : (n + 1) * (m + 1) = (n * m + n + m) + 1 := by
  show Nat.succ n * Nat.succ m = Nat.succ (n * m + n + m)
  rw [Nat.mul_succ, Nat.succ_mul, Nat.add_succ, Nat.add_assoc, Nat.add_comm m n, ← Nat.add_assoc]

theorem ax_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  obtain ⟨n, rfl⟩ := ax_exists_succ_of_pos ha
  obtain ⟨m, rfl⟩ := ax_exists_succ_of_pos hb
  rw [← Int.natCast_mul, axNat_succ_mul_succ]
  exact ax_pos_ofNat_succ _

theorem ax_add_pos_of_pos_of_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  obtain ⟨n, rfl⟩ := ax_exists_succ_of_pos ha
  obtain ⟨m, rfl⟩ := ax_exists_nat_of_nonneg_of_le hb
  rw [← Int.natCast_add]
  have e : n + 1 + m = (n + m) + 1 := by
    rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]
  rw [e]
  exact ax_pos_ofNat_succ _

theorem ax_add_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  ax_add_pos_of_pos_of_nonneg ha (ax_nonneg_of_pos hb)

theorem ax_sq_pos_of_ne_zero {a : Int} (h : a ≠ 0) : 0 < a * a := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => exact (h rfl).elim
      | succ m =>
          show (0 : Int) < (((Nat.succ m : Nat) : Int) * ((Nat.succ m : Nat) : Int))
          rw [← Int.natCast_mul]
          show (0 : Int) < (((m + 1) * (m + 1) : Nat) : Int)
          rw [axNat_succ_mul_succ]
          exact ax_pos_ofNat_succ _
  | negSucc n =>
      show (0 : Int) < (Int.negSucc n * Int.negSucc n)
      rw [Int.negSucc_mul_negSucc, ← Int.natCast_mul]
      show (0 : Int) < (((n + 1) * (n + 1) : Nat) : Int)
      rw [axNat_succ_mul_succ]
      exact ax_pos_ofNat_succ _

theorem ax_neg_add_one (a : Int) : -(a + 1) = -a + -1 := by
  rw [ax_neg_add]

theorem ax_sub_add_one_eq (a b c : Int) : c - (a + 1) = (c - (b + 1)) + (b - a) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    ax_neg_add_one, ax_neg_add_one,
    ax_add_assoc c (-b + -1) (b + -a), ax_add_assoc (-b) (-1) (b + -a),
    ax_add_comm (-1) (b + -a), ← ax_add_assoc (-b) (b + -a) (-1),
    ← ax_add_assoc (-b) b (-a), ax_add_left_neg, ax_zero_add]

theorem ax_sub_succ_self (a : Int) : a - (a + 1) = -1 := by
  rw [Int.sub_eq_add_neg, ax_neg_add_one, ← ax_add_assoc, ax_add_right_neg, ax_zero_add]

theorem ax_sub_sub_one_eq (x y : Int) : x - y - 1 = x - (y + 1) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_neg_add_one, ← ax_add_assoc]

theorem ax_sub_add_one_add_eq (a b : Int) : (b - (a + 1)) + (a - b) = -1 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_neg_add_one, ax_add_assoc,
    ax_add_assoc (-a) (-1) (a + -b), ax_add_comm (-1) (a + -b),
    ← ax_add_assoc (-a) (a + -b) (-1), ← ax_add_assoc (-a) a (-b),
    ax_add_left_neg, ax_zero_add, ← ax_add_assoc b (-b) (-1), ax_add_right_neg, ax_zero_add]

theorem ax_not_lt_of_ge {a b : Int} (h : b ≤ a) : ¬a < b := by
  intro hlt
  have h1 : Int.NonNeg (b - (a + 1)) := hlt
  have h2 : Int.NonNeg (a - b) := ax_le_def.mp h
  obtain ⟨n, hn⟩ := ax_exists_nat_of_nonneg h1
  obtain ⟨m, hm⟩ := ax_exists_nat_of_nonneg h2
  have e := ax_sub_add_one_add_eq a b
  rw [hn, hm, ← Int.natCast_add] at e
  cases e

theorem ax_le_refl (a : Int) : a ≤ a := by
  show Int.NonNeg (a - a)
  rw [Int.sub_eq_add_neg, ax_add_right_neg]
  exact Int.NonNeg.mk 0

theorem ax_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  show Int.NonNeg (b - a)
  have h2 : Int.NonNeg (b - (a + 1)) := h
  obtain ⟨n, hn⟩ := ax_exists_nat_of_nonneg h2
  have e : b - a = (b - (a + 1)) + 1 := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_neg_add_one,
      ax_add_assoc b (-a + -1) 1, ax_add_assoc (-a) (-1) 1, ax_add_left_neg, Int.add_zero]
  rw [e, hn, ← Int.natCast_add_one]
  exact Int.NonNeg.mk (n + 1)

theorem ax_lt_of_le_of_lt {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 : Int.NonNeg (b - a) := ax_le_def.mp hab
  have h2 : Int.NonNeg (c - (b + 1)) := hbc
  obtain ⟨n, hn⟩ := ax_exists_nat_of_nonneg h1
  obtain ⟨m, hm⟩ := ax_exists_nat_of_nonneg h2
  show Int.NonNeg (c - (a + 1))
  rw [ax_sub_add_one_eq, hm, hn, ← Int.natCast_add]
  exact Int.NonNeg.mk _

theorem ax_negSucc_add_one (n : Nat) : Int.negSucc n + 1 = -((n : Int)) := by
  rw [Int.negSucc_eq, ax_neg_add, ax_add_assoc (-((n : Int))) (-1) 1, ax_add_left_neg, Int.add_zero]

theorem ax_le_of_not_lt {a b : Int} (h : ¬a < b) : b ≤ a := by
  cases a with
  | ofNat n =>
      cases b with
      | ofNat m =>
          by_cases hc : m ≤ n
          · show Int.NonNeg (((n : Int)) - ((m : Int)))
            rw [ax_ofNat_sub_ofNat, ax_subNatNat_of_le hc]
            exact Int.NonNeg.mk _
          · exfalso
            apply h
            show Int.NonNeg (((m : Int)) - (((n : Int)) + 1))
            rw [← Int.natCast_add_one, ax_ofNat_sub_ofNat,
              ax_subNatNat_of_le (Nat.lt_of_not_ge hc)]
            exact Int.NonNeg.mk _
      | negSucc m =>
          show Int.NonNeg (((n : Int)) - Int.negSucc m)
          rw [Int.sub_eq_add_neg, Int.neg_negSucc, ← Int.natCast_add]
          exact Int.NonNeg.mk _
  | negSucc n =>
      cases b with
      | ofNat m =>
          exfalso
          apply h
          show Int.NonNeg (((m : Int)) - (Int.negSucc n + 1))
          rw [ax_negSucc_add_one, Int.sub_eq_add_neg, ax_neg_neg, ← Int.natCast_add]
          exact Int.NonNeg.mk _
      | negSucc m =>
          by_cases hle : n ≤ m
          · show Int.NonNeg (Int.negSucc n - Int.negSucc m)
            rw [Int.sub_eq_add_neg, Int.neg_negSucc, Int.negSucc_add_ofNat,
              ax_subNatNat_of_le (Nat.succ_le_succ hle)]
            exact Int.NonNeg.mk _
          · exfalso
            apply h
            have hlt : m < n := Nat.lt_of_not_ge hle
            show Int.NonNeg (Int.negSucc m - (Int.negSucc n + 1))
            rw [ax_negSucc_add_one, Int.sub_eq_add_neg, ax_neg_neg, Int.negSucc_add_ofNat,
              ax_subNatNat_of_le hlt]
            exact Int.NonNeg.mk _

theorem ax_pos_sub_iff {x y : Int} : 0 < x - y ↔ y < x := by
  constructor
  · intro h
    have h2 : Int.NonNeg (x - y - 1) := h
    show Int.NonNeg (x - (y + 1))
    rw [← ax_sub_sub_one_eq]
    exact h2
  · intro h
    have h2 : Int.NonNeg (x - (y + 1)) := h
    show Int.NonNeg (x - y - 1)
    rw [ax_sub_sub_one_eq]
    exact h2

theorem ax_sub_nonneg_iff {x y : Int} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    show Int.NonNeg (x - y)
    rw [← ax_sub_zero (x - y)]
    exact h
  · intro h
    have h2 : Int.NonNeg (x - y) := ax_le_def.mp h
    show Int.NonNeg (x - y - 0)
    rw [ax_sub_zero]
    exact h2

theorem ax_neg_pos {x : Int} (h : 0 < x) : -x < 0 := by
  show Int.NonNeg (0 - (-x + 1))
  rw [Int.sub_eq_add_neg, ax_neg_add, ax_neg_neg, ax_zero_add]
  exact h

theorem ax_neg_sub (a b : Int) : -(a - b) = b - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_neg_add, ax_neg_neg, ax_add_comm]

theorem ax_add_sub_add_cancel_eq (a b c : Int) : (b + c) - (a + c) = b - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_neg_add, ax_add_assoc,
    ax_add_comm c (-a + -c), ← ax_add_assoc b (-a + -c) c, ← ax_add_assoc b (-a) (-c),
    ax_add_assoc (b + -a) (-c) c, ax_add_left_neg, Int.add_zero]

theorem ax_add_le_add_right {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  have h2 : Int.NonNeg (b - a) := ax_le_def.mp h
  show Int.NonNeg ((b + c) - (a + c))
  rw [ax_add_sub_add_cancel_eq]
  exact h2

theorem ax_mul_le_mul_of_nonneg_right {a b : Int} (h : a ≤ b) {c : Int} (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : (0 : Int) ≤ (b - a) * c := ax_mul_nonneg (ax_sub_nonneg_iff.mpr h) hc
  have h3 : Int.NonNeg ((b - a) * c) := by
    rw [← ax_sub_zero ((b - a) * c)]; exact h1
  show Int.NonNeg (b * c - a * c)
  rw [← ax_sub_mul]
  exact h3

theorem ax_mul_le_mul_of_nonneg_left {c : Int} (hc : 0 ≤ c) {a b : Int} (h : a ≤ b) :
    c * a ≤ c * b := by
  have h1 : (0 : Int) ≤ c * (b - a) := ax_mul_nonneg hc (ax_sub_nonneg_iff.mpr h)
  have h3 : Int.NonNeg (c * (b - a)) := by
    rw [← ax_sub_zero (c * (b - a))]; exact h1
  show Int.NonNeg (c * b - c * a)
  rw [← ax_mul_sub]
  exact h3

theorem ax_mul_sub_sub_one_eq (a b c : Int) : b * c - (a * c + 1) = (b - a) * c - 1 := by
  rw [ax_sub_mul, ← ax_sub_sub_one_eq]

theorem ax_mul_lt_mul_of_pos_right {a b : Int} (h : a < b) {c : Int} (hc : 0 < c) :
    a * c < b * c := by
  obtain ⟨n, hn⟩ := ax_exists_succ_of_pos (ax_pos_sub_iff.mpr h)
  obtain ⟨m, rfl⟩ := ax_exists_succ_of_pos hc
  show Int.NonNeg (b * (((m + 1 : Nat) : Int)) - (a * (((m + 1 : Nat) : Int)) + 1))
  rw [ax_mul_sub_sub_one_eq, hn, ← Int.natCast_mul, axNat_succ_mul_succ, Int.natCast_add_one,
    ax_add_sub_one_cancel]
  exact Int.NonNeg.mk _

theorem ax_mul_lt_mul_of_pos_left {c : Int} (hc : 0 < c) {a b : Int} (h : a < b) :
    c * a < c * b := by
  obtain ⟨n, hn⟩ := ax_exists_succ_of_pos (ax_pos_sub_iff.mpr h)
  obtain ⟨m, rfl⟩ := ax_exists_succ_of_pos hc
  show Int.NonNeg ((((m + 1 : Nat) : Int)) * b - ((((m + 1 : Nat) : Int)) * a + 1))
  have e : (((m + 1 : Nat) : Int)) * b - ((((m + 1 : Nat) : Int)) * a + 1) =
      (((m + 1 : Nat) : Int)) * (b - a) - 1 := by
    rw [ax_mul_sub, ← ax_sub_sub_one_eq]
  rw [e, hn, ← Int.natCast_mul, axNat_succ_mul_succ, Int.natCast_add_one,
    ax_add_sub_one_cancel]
  exact Int.NonNeg.mk _

theorem ax_mul_nonpos_of_nonpos_right {p q : Int} (hp : 0 < p) (hq : q ≤ 0) : p * q ≤ 0 := by
  have h1 : Int.NonNeg (-q) := by
    have hh : Int.NonNeg (0 - q) := ax_le_def.mp hq
    rwa [ax_zero_sub] at hh
  have h1' : (0 : Int) ≤ -q := by
    show Int.NonNeg (-q - 0)
    rw [ax_sub_zero]
    exact h1
  obtain ⟨n, hn⟩ := ax_exists_nat_of_nonneg_of_le h1'
  have hq2 : q = -((n : Int)) := by
    rw [← ax_neg_neg q, hn]
  have hp0 : (0 : Int) ≤ p * ((n : Int)) := ax_mul_nonneg (ax_nonneg_of_pos hp) (ax_ofNat_nonneg n)
  have h3 : Int.NonNeg (p * ((n : Int))) := by
    rw [← ax_sub_zero (p * ((n : Int)))]; exact hp0
  rw [hq2, ax_mul_neg]
  show Int.NonNeg (0 - -(p * ((n : Int))))
  rw [ax_zero_sub, ax_neg_neg]
  exact h3

theorem ax_pos_of_mul_pos_left {p q : Int} (hp : 0 < p) (h : 0 < p * q) : 0 < q := by
  by_cases hq : 0 < q
  · exact hq
  · have hle : q ≤ 0 := ax_le_of_not_lt hq
    have hnp : p * q ≤ 0 := ax_mul_nonpos_of_nonpos_right hp hle
    exact absurd h (ax_not_lt_of_ge hnp)

theorem ax_mul_lt_of_factor_lt_one {f S : Int} (_hf0 : 0 ≤ f) (hf : f < 1) (hS : 0 < S) :
    f * S < S := by
  obtain ⟨n, hn⟩ := ax_exists_succ_of_pos (ax_pos_sub_iff.mpr hf)
  obtain ⟨m, rfl⟩ := ax_exists_succ_of_pos hS
  show Int.NonNeg ((((m + 1 : Nat) : Int)) - (f * (((m + 1 : Nat) : Int)) + 1))
  have e : (((m + 1 : Nat) : Int)) - (f * (((m + 1 : Nat) : Int)) + 1) =
      (1 - f) * (((m + 1 : Nat) : Int)) - 1 := by
    rw [ax_sub_mul, Int.one_mul, ← ax_sub_sub_one_eq]
  rw [e, hn, ← Int.natCast_mul, axNat_succ_mul_succ, Int.natCast_add_one,
    ax_add_sub_one_cancel]
  exact Int.NonNeg.mk _

theorem ax_mul_gt_of_factor_gt_one {f S : Int} (hf : 1 < f) (hS : 0 < S) : S < f * S := by
  obtain ⟨n, hn⟩ := ax_exists_succ_of_pos (ax_pos_sub_iff.mpr hf)
  obtain ⟨m, rfl⟩ := ax_exists_succ_of_pos hS
  show Int.NonNeg (f * (((m + 1 : Nat) : Int)) - ((((m + 1 : Nat) : Int)) + 1))
  have e : f * (((m + 1 : Nat) : Int)) - ((((m + 1 : Nat) : Int)) + 1) =
      (f - 1) * (((m + 1 : Nat) : Int)) - 1 := by
    rw [ax_sub_mul, Int.one_mul, ← ax_sub_sub_one_eq]
  rw [e, hn, ← Int.natCast_mul, axNat_succ_mul_succ, Int.natCast_add_one,
    ax_add_sub_one_cancel]
  exact Int.NonNeg.mk _

/-! ### Expansion helpers -/

theorem ax_neg_mul_neg (a b : Int) : -a * -b = a * b := by
  rw [ax_neg_mul, ax_mul_neg, ax_neg_neg]

theorem ax_sq_add (a b : Int) : (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by
  rw [ax_add_mul, ax_mul_add, ax_mul_add, ax_add_assoc (a * a) (a * b) (b * a + b * b),
    ← ax_add_assoc (a * b) (b * a) (b * b), ← ax_add_assoc (a * a) (a * b + b * a) (b * b)]

theorem ax_sq_sub (a b : Int) : (a - b) * (a - b) = a * a - (a * b + b * a) + b * b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_sq_add, ax_mul_neg, ax_neg_mul,
    ax_neg_mul_neg, ax_neg_add_rev, ← Int.sub_eq_add_neg]

theorem ax_sq_add3 (p q r : Int) :
    (p + q + r) * (p + q + r) = (p * p + (p * q + q * p) + q * q) + ((p * r + q * r) + (r * p + r * q)) + r * r := by
  rw [ax_sq_add, ax_sq_add, ax_add_mul, ax_mul_add]

theorem ax_mul_four_swap (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [ax_mul_assoc a b (c * d), ← ax_mul_assoc b c d, ax_mul_comm b c, ax_mul_assoc c b d,
    ← ax_mul_assoc a c (b * d)]

theorem ax_mul_sqd_gen (p q t : Int) : p * t * (q * t) = p * q * (t * t) := by
  rw [ax_mul_assoc p t (q * t), ← ax_mul_assoc t q t, ax_mul_comm t q, ax_mul_assoc q t t,
    ← ax_mul_assoc p q (t * t)]

theorem ax_two_mul_left2 (p q : Int) : (2 * p) * q = 2 * (p * q) := by
  rw [ax_two_mul p, ax_add_mul, ← ax_two_mul (p * q)]

theorem ax_mul_two_left (a b : Int) : a * (2 * b) = 2 * (a * b) := by
  rw [ax_two_mul b, ax_mul_add, ← ax_two_mul (a * b)]

theorem ax_add_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [ax_add_assoc a b (c + d), ax_add_comm b (c + d), ← ax_add_assoc a (c + d) b,
    ← ax_add_assoc a c d, ax_add_right_comm (a + c) d b, ax_add_assoc (a + c) b d]

theorem ax_sylvester2_sos (a b c x y : Int) :
    (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) =
      a * (a * (x * x) + 2 * b * x * y + c * (y * y)) := by
  rw [ax_sq_add, ax_mul_sqd_gen a a x, ax_mul_sqd_gen b b y, ax_mul_four_swap a x b y,
    ax_mul_four_swap b y a x, ax_mul_comm b a, ax_mul_comm y x, ← ax_two_mul ((a * b) * (x * y)),
    ax_sub_mul, ax_mul_add, ax_mul_add, ← ax_mul_assoc a a (x * x),
    ← ax_mul_assoc a ((2 * b) * x) y, ← ax_mul_assoc a (2 * b) x, ax_mul_two_left a b,
    ax_mul_assoc (2 * (a * b)) x y, ax_two_mul_left2 (a * b) (x * y), ← ax_mul_assoc a c (y * y)]
  rw [ax_add_assoc ((a * a) * (x * x)) (2 * ((a * b) * (x * y))) ((b * b) * (y * y)),
    ax_add_assoc ((a * a) * (x * x)) (2 * ((a * b) * (x * y)) + (b * b) * (y * y)) ((a * c) * (y * y) - (b * b) * (y * y)),
    ax_add_assoc (2 * ((a * b) * (x * y))) ((b * b) * (y * y)) ((a * c) * (y * y) - (b * b) * (y * y)),
    Int.sub_eq_add_neg, ← ax_add_assoc ((b * b) * (y * y)) ((a * c) * (y * y)) (-((b * b) * (y * y))),
    ax_add_right_comm ((b * b) * (y * y)) ((a * c) * (y * y)) (-((b * b) * (y * y))),
    ax_add_right_neg, ax_zero_add,
    ← ax_add_assoc ((a * a) * (x * x)) (2 * ((a * b) * (x * y))) ((a * c) * (y * y))]

theorem ax_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  have h3 : Int.NonNeg (b - a) := ax_le_def.mp h1
  have h4 : Int.NonNeg (a - b) := ax_le_def.mp h2
  obtain ⟨n, hn⟩ := ax_exists_nat_of_nonneg h3
  obtain ⟨m, hm⟩ := ax_exists_nat_of_nonneg h4
  have e : (b - a) + (a - b) = 0 := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_add_assoc b (-a) (a + -b),
      ax_add_comm (-a) (a + -b), ← ax_add_assoc b (a + -b) (-a), ← ax_add_assoc b a (-b),
      ax_add_right_comm (b + a) (-b) (-a), ax_add_assoc b a (-a), ax_add_right_neg,
      Int.add_zero, ax_add_right_neg]
  rw [hn, hm, ← Int.natCast_add] at e
  have hnm : n + m = 0 := by
    have hh := congrArg Int.toNat e
    exact hh
  have hn0 : n = 0 := by
    cases n with
    | zero => rfl
    | succ n' => rw [Nat.succ_add] at hnm; cases hnm
  have hm0 : m = 0 := by
    cases m with
    | zero => rfl
    | succ m' => rw [Nat.add_succ] at hnm; cases hnm
  rw [hm0] at hm
  have e3 : a = b + (a - b) := by
    rw [Int.sub_eq_add_neg, ax_add_left_comm b a (-b), ax_add_right_neg, Int.add_zero]
  rw [e3, hm, Int.natCast_zero, Int.add_zero]

theorem ax_lt_of_le_of_ne {a b : Int} (h : a ≤ b) (hne : a ≠ b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exfalso; exact hne (ax_le_antisymm h (ax_le_of_not_lt hlt))

theorem ax_pos_neg_of_neg_lt {x : Int} (h : x < 0) : 0 < -x := by
  show Int.NonNeg (-x - 1)
  rw [← ax_zero_sub x, ax_sub_sub_one_eq]
  exact h

theorem ax_neg_lt_of_pos_neg {x : Int} (h : 0 < -x) : x < 0 := by
  show Int.NonNeg (0 - (x + 1))
  have h2 : Int.NonNeg (-x - 1) := h
  rw [← ax_sub_sub_one_eq, ax_zero_sub]
  exact h2

theorem ax_add_pos_of_nonneg_of_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [ax_add_comm]
  exact ax_add_pos_of_pos_of_nonneg hb ha

theorem ax_nonneg_of_mul_nonneg_left {p q : Int} (hp : 0 < p) (h : 0 ≤ p * q) : 0 ≤ q := by
  by_cases hq : 0 < q
  · exact ax_nonneg_of_pos hq
  · have hle : q ≤ 0 := ax_le_of_not_lt hq
    by_cases heq : q = 0
    · rw [heq]; exact ax_le_refl 0
    · exfalso
      have hlt : q < 0 := ax_lt_of_le_of_ne hle heq
      have hpos : 0 < p * (-q) := ax_mul_pos hp (ax_pos_neg_of_neg_lt hlt)
      rw [ax_mul_neg] at hpos
      exact absurd (ax_neg_lt_of_pos_neg hpos) (ax_not_lt_of_ge h)

theorem sylvester2_pos {a b c x y : Int} (ha : 0 < a) (hdet : 0 < a * c - b * b)
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  rw [ax_pow_two, ax_pow_two]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      cases hxy with
      | inl hx => exact hx
      | inr hy0 => exact (hy0 hy).elim
    rw [hy, Int.mul_zero, ax_zero_mul, Int.mul_zero, Int.add_zero, Int.add_zero]
    exact ax_mul_pos ha (ax_sq_pos_of_ne_zero hx)
  · have hyy : 0 < y * y := ax_sq_pos_of_ne_zero hy
    have hterm : 0 < (a * c - b * b) * (y * y) := ax_mul_pos hdet hyy
    have hsum : 0 < (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) :=
      ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg _) hterm
    rw [ax_sylvester2_sos] at hsum
    exact ax_pos_of_mul_pos_left ha hsum

theorem ax_sylvester2_nonneg {a b c x y : Int} (ha : 0 < a) (hdet : 0 ≤ a * c - b * b) :
    0 ≤ a * (x * x) + 2 * b * x * y + c * (y * y) := by
  have hsum : 0 ≤ a * (a * (x * x) + 2 * b * x * y + c * (y * y)) := by
    rw [← ax_sylvester2_sos]
    exact ax_add_nonneg (ax_sq_nonneg _) (ax_mul_nonneg hdet (ax_sq_nonneg y))
  exact ax_nonneg_of_mul_nonneg_left ha hsum

theorem sylvester2_diag_pos {a c x y : Int} (ha : 0 < a) (hc : 0 < c)
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + c * y ^ 2 := by
  rw [ax_pow_two, ax_pow_two]
  have hdet : 0 < a * c - 0 * 0 := by
    rw [ax_zero_mul, ax_sub_zero]
    exact ax_mul_pos ha hc
  have h := sylvester2_pos (b := 0) ha hdet hxy
  rw [ax_pow_two, ax_pow_two, Int.mul_zero, ax_zero_mul, ax_zero_mul, Int.add_zero] at h
  exact h

theorem sylvester2_neg_witness {a b c : Int} (ha : 0 < a) (hdet : a * c - b * b < 0) :
    a * (b * b) + 2 * b * b * (-a) + c * ((-a) * (-a)) < 0 := by
  have e : a * (b * b) + 2 * b * b * (-a) + c * ((-a) * (-a)) = a * (a * c - b * b) := by
    rw [ax_neg_mul_neg, ax_mul_sub, ax_two_mul_left2 b b, ax_two_mul_left2 (b * b) (-a),
      ax_mul_neg, ax_mul_neg, ax_mul_comm (b * b) a, ← ax_two_mul_left2 a (b * b),
      ax_two_mul a, ax_add_mul, ax_neg_add]
    rw [ax_add_assoc (a * (b * b)) (-(a * (b * b)) + -(a * (b * b))) (c * (a * a)),
      ax_add_assoc (-(a * (b * b))) (-(a * (b * b))) (c * (a * a)),
      ← ax_add_assoc (a * (b * b)) (-(a * (b * b))) (-(a * (b * b)) + c * (a * a)),
      ax_add_right_neg, ax_zero_add, ax_add_comm (-(a * (b * b))) (c * (a * a)),
      Int.sub_eq_add_neg, ax_mul_comm c (a * a), ax_mul_assoc a a c]
  rw [e]
  have h2 : 0 < -(a * c - b * b) := ax_pos_neg_of_neg_lt hdet
  have h3 : 0 < a * -(a * c - b * b) := ax_mul_pos ha h2
  rw [ax_mul_neg] at h3
  exact ax_neg_lt_of_pos_neg h3

theorem sylvester2_det_neg_of_neg_form {a b c x y : Int} (ha : 0 < a)
    (hform : a * (x * x) + 2 * b * x * y + c * (y * y) < 0) : a * c - b * b < 0 := by
  by_cases hdet : 0 < a * c - b * b
  · exfalso
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · exfalso
          rw [hx, hy, ax_zero_mul] at hform
          repeat rw [Int.mul_zero] at hform
          rw [Int.add_zero, Int.add_zero] at hform
          exact ax_not_lt_of_ge (ax_le_refl 0) hform
        · exact Or.inr hy
      · exact Or.inl hx
    have hpos : 0 < a * (x * x) + 2 * b * x * y + c * (y * y) := by
      have hh := sylvester2_pos ha hdet hxy
      rwa [ax_pow_two, ax_pow_two] at hh
    exact absurd (ax_lt_of_le_of_lt (ax_nonneg_of_pos hpos) hform) (ax_not_lt_of_ge (ax_le_refl 0))
  · have hle : a * c - b * b ≤ 0 := ax_le_of_not_lt hdet
    by_cases heq : a * c - b * b = 0
    · have hnn : 0 ≤ a * (x * x) + 2 * b * x * y + c * (y * y) := by
        apply ax_sylvester2_nonneg ha
        rw [heq]
        exact ax_le_refl 0
      exact absurd hform (ax_not_lt_of_ge hnn)
    · exact ax_lt_of_le_of_ne hle heq

/-! ### Curl energy identities -/

theorem curl_gram_offdiag (a b : Int) :
    a * (-b) + b * a = 0 ∧ b * a + a * (-b) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ax_mul_neg, ax_mul_comm b a, ax_add_left_neg]
  · rw [ax_mul_neg, ax_mul_comm b a, ax_add_right_neg]

theorem curl_energy_identity (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) =
      (a * a + b * b) * (x * x + y * y) := by
  rw [ax_sq_sub, ax_sq_add, ax_mul_sqd_gen a a x, ax_mul_sqd_gen b b y, ax_mul_sqd_gen b b x,
    ax_mul_sqd_gen a a y, ax_mul_four_swap a x b y, ax_mul_four_swap b y a x,
    ax_mul_four_swap b x a y, ax_mul_four_swap a y b x, ax_mul_comm b a, ax_mul_comm y x,
    ← ax_two_mul ((a * b) * (x * y)), ax_add_mul, ax_mul_add, ax_mul_add,
    Int.sub_eq_add_neg]
  rw [ax_add_assoc ((a * a) * (x * x) + -(2 * ((a * b) * (x * y)))) ((b * b) * (y * y))
      (((b * b) * (x * x) + 2 * ((a * b) * (x * y))) + (a * a) * (y * y)),
    ← ax_add_assoc ((b * b) * (y * y)) ((b * b) * (x * x) + 2 * ((a * b) * (x * y))) ((a * a) * (y * y)),
    ← ax_add_assoc ((b * b) * (y * y)) ((b * b) * (x * x)) (2 * ((a * b) * (x * y))),
    ax_add_right_comm ((b * b) * (y * y) + (b * b) * (x * x)) (2 * ((a * b) * (x * y))) ((a * a) * (y * y)),
    ← ax_add_assoc ((a * a) * (x * x) + -(2 * ((a * b) * (x * y))))
      (((b * b) * (y * y) + (b * b) * (x * x)) + (a * a) * (y * y)) (2 * ((a * b) * (x * y))),
    ax_add_assoc ((a * a) * (x * x) + -(2 * ((a * b) * (x * y))))
      (((b * b) * (y * y) + (b * b) * (x * x)) + (a * a) * (y * y)) (2 * ((a * b) * (x * y)))]
  rw [← ax_add_assoc ((a * a) * (x * x) + -(2 * ((a * b) * (x * y))))
      (((b * b) * (y * y) + (b * b) * (x * x)) + (a * a) * (y * y)) (2 * ((a * b) * (x * y))),
    ax_add_right_comm ((a * a) * (x * x) + -(2 * ((a * b) * (x * y))))
      (((b * b) * (y * y) + (b * b) * (x * x)) + (a * a) * (y * y)) (2 * ((a * b) * (x * y))),
    ax_add_right_comm ((a * a) * (x * x)) (-(2 * ((a * b) * (x * y)))) (2 * ((a * b) * (x * y))),
    ax_add_assoc ((a * a) * (x * x)) (2 * ((a * b) * (x * y))) (-(2 * ((a * b) * (x * y)))),
    ax_add_right_neg, Int.add_zero,
    ← ax_add_assoc ((a * a) * (x * x)) ((b * b) * (y * y) + (b * b) * (x * x)) ((a * a) * (y * y)),
    ← ax_add_assoc ((a * a) * (x * x)) ((b * b) * (y * y)) ((b * b) * (x * x)),
    ax_add_right_comm ((a * a) * (x * x) + (b * b) * (y * y)) ((b * b) * (x * x)) ((a * a) * (y * y)),
    ax_add_assoc ((a * a) * (x * x) + (b * b) * (y * y)) ((a * a) * (y * y)) ((b * b) * (x * x)),
    ax_add_swap ((a * a) * (x * x)) ((b * b) * (y * y)) ((a * a) * (y * y)) ((b * b) * (x * x)),
    ax_add_comm ((b * b) * (y * y)) ((b * b) * (x * x))]

theorem curl_energy_decay {a b x y : Int} (ha : a * a + b * b < 1)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) < x * x + y * y := by
  have hS : 0 < x * x + y * y := by
    cases hxy with
    | inl hx => exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hx) (ax_sq_nonneg y)
    | inr hy => exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg x) (ax_sq_pos_of_ne_zero hy)
  rw [curl_energy_identity]
  exact ax_mul_lt_of_factor_lt_one (ax_add_nonneg (ax_sq_nonneg a) (ax_sq_nonneg b)) ha hS

theorem curl_energy_growth {a b x y : Int} (ha : 1 < a * a + b * b)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    x * x + y * y < (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) := by
  have hS : 0 < x * x + y * y := by
    cases hxy with
    | inl hx => exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hx) (ax_sq_nonneg y)
    | inr hy => exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg x) (ax_sq_pos_of_ne_zero hy)
  rw [curl_energy_identity]
  exact ax_mul_gt_of_factor_gt_one ha hS

theorem curl_energy_neutral {a b x y : Int} (ha : a * a + b * b = 1) :
    (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) = x * x + y * y := by
  rw [curl_energy_identity, ha, Int.one_mul]

theorem curl_det_formula (a b : Int) :
    a * a - (-b) * b = a * a + b * b ∧ a + a = 2 * a := by
  refine ⟨?_, (ax_two_mul a).symm⟩
  rw [ax_neg_mul, Int.sub_eq_add_neg, ax_neg_neg]

theorem curl_pow2_energy (a b x y : Int) :
    (a * (a * x - b * y) - b * (b * x + a * y)) * (a * (a * x - b * y) - b * (b * x + a * y)) +
      (b * (a * x - b * y) + a * (b * x + a * y)) * (b * (a * x - b * y) + a * (b * x + a * y)) =
      (a * a + b * b) * ((a * a + b * b) * (x * x + y * y)) := by
  have h2 := curl_energy_identity a b (a * x - b * y) (b * x + a * y)
  have h1 := curl_energy_identity a b x y
  rw [h2, h1]

theorem curl_lyapunov_identity (a b x y : Int) :
    (x * x + y * y) - ((a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y)) =
      (1 - (a * a + b * b)) * (x * x + y * y) := by
  rw [curl_energy_identity, ax_sub_mul, Int.one_mul]

theorem curl_sq_sum_factor (a b : Int) :
    (a * a + b * b) * (a * a + b * b) = a * a * (a * a) + 2 * (a * a) * (b * b) + (b * b) * (b * b) := by
  rw [ax_sq_add, ax_mul_comm (b * b) (a * a), ← ax_two_mul ((a * a) * (b * b)),
    ax_two_mul_left2 (a * a) (b * b)]

theorem curl_gram_dot (a b x y u v : Int) :
    (a * x - b * y) * (a * u - b * v) + (b * x + a * y) * (b * u + a * v) =
      (a * a + b * b) * (x * u + y * v) := by
  rw [ax_sub_mul, ax_mul_sub, ax_mul_sub, ax_add_mul, ax_mul_add, ax_mul_add,
    ax_mul_four_swap a x a u, ax_mul_four_swap a x b v, ax_mul_four_swap b y a u,
    ax_mul_four_swap b y b v, ax_mul_four_swap b x b u, ax_mul_four_swap b x a v,
    ax_mul_four_swap a y b u, ax_mul_four_swap a y a v, ax_mul_comm b a,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_neg_add, ax_neg_neg,
    ax_add_mul, ax_mul_add, ax_mul_add]
  rw [ax_add_assoc ((a * a) * (x * u) + -((a * b) * (x * v)))
      (-((a * b) * (y * u)) + (b * b) * (y * v))
      (((b * b) * (x * u) + (a * b) * (x * v)) + ((a * b) * (y * u) + (a * a) * (y * v))),
    ← ax_add_assoc (-((a * b) * (y * u)) + (b * b) * (y * v))
      ((b * b) * (x * u) + (a * b) * (x * v)) ((a * b) * (y * u) + (a * a) * (y * v)),
    ax_add_right_comm (-((a * b) * (y * u)) + (b * b) * (y * v))
      ((b * b) * (x * u) + (a * b) * (x * v)) ((a * b) * (y * u) + (a * a) * (y * v)),
    ← ax_add_assoc (-((a * b) * (y * u)) + (b * b) * (y * v)) ((a * b) * (y * u)) ((a * a) * (y * v)),
    ax_add_right_comm (-((a * b) * (y * u))) ((b * b) * (y * v)) ((a * b) * (y * u)),
    ax_add_left_neg, ax_zero_add,
    ← ax_add_assoc ((a * a) * (x * u) + -((a * b) * (x * v)))
      ((b * b) * (y * v) + (a * a) * (y * v)) ((b * b) * (x * u) + (a * b) * (x * v)),
    ax_add_right_comm ((a * a) * (x * u) + -((a * b) * (x * v)))
      ((b * b) * (y * v) + (a * a) * (y * v)) ((b * b) * (x * u) + (a * b) * (x * v)),
    ← ax_add_assoc ((a * a) * (x * u) + -((a * b) * (x * v))) ((b * b) * (x * u)) ((a * b) * (x * v)),
    ax_add_right_comm ((a * a) * (x * u) + -((a * b) * (x * v))) ((b * b) * (x * u)) ((a * b) * (x * v)),
    ax_add_assoc ((a * a) * (x * u)) (-((a * b) * (x * v))) ((a * b) * (x * v)),
    ax_add_left_neg, Int.add_zero,
    ax_add_comm ((b * b) * (y * v)) ((a * a) * (y * v)),
    ax_add_swap ((a * a) * (x * u)) ((b * b) * (x * u)) ((a * a) * (y * v)) ((b * b) * (y * v))]

/-! ### Schur-Cohn triangle -/

theorem ax_add_mul_sub_sq (a b : Int) : (a + b) * (a - b) = a * a - b * b := by
  rw [ax_add_mul, ax_mul_sub, ax_mul_sub, ax_mul_comm b a, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg,
    ax_add_assoc (a * a) (-(a * b)) (a * b + - (b * b)),
    ← ax_add_assoc (-(a * b)) (a * b) (-(b * b)), ax_add_left_neg, ax_zero_add,
    ← Int.sub_eq_add_neg]

theorem schur_d_lt_one (_t d : Int) (h : 0 < 1 - d) : d < 1 := ax_pos_sub_iff.mp h

theorem schur_margins_give_bounds (t d : Int)
    (hm : 0 < 1 - d ∧ 0 < 1 + t + d ∧ 0 < 1 - t + d) :
    d < 1 ∧ -1 < d ∧ t < 2 ∧ -2 < t := by
  obtain ⟨h1, h2, h3⟩ := hm
  have e1 : 1 + t + d = (1 + d) + t := by
    rw [ax_add_assoc, ax_add_comm t d, ← ax_add_assoc]
  have e2 : 1 - t + d = (1 + d) + -t := by
    rw [Int.sub_eq_add_neg, ax_add_assoc, ax_add_comm (-t) d, ← ax_add_assoc]
  have hd1 : d < 1 := ax_pos_sub_iff.mp h1
  have hdm1 : -1 < d := by
    have hs : 0 < 2 * (1 + d) := by
      have hh := ax_add_pos h2 h3
      rwa [e1, e2, ax_add_swap (1 + d) t (1 + d) (-t), ax_add_right_neg, Int.add_zero,
        ← ax_two_mul (1 + d)] at hh
    have hpos : 0 < 1 + d := ax_pos_of_mul_pos_left (ax_pos_ofNat_succ 1) hs
    exact ax_pos_sub_iff.mp (by
      rw [Int.sub_eq_add_neg, ax_neg_neg, ax_add_comm d 1]; exact hpos)
  have ht2 : t < 2 := by
    have hs : 0 < 2 - t := by
      have hh := ax_add_pos h3 h1
      have e : (1 - t + d) + (1 - d) = 2 - t := by
        rw [e2, Int.sub_eq_add_neg, ax_add_right_comm (1 + d) (-t) (1 + -d),
          ax_add_right_comm 1 d (1 + -d), ← ax_add_assoc 1 1 (-d),
          show (1 + 1 : Int) = 2 from rfl, ax_add_assoc 2 (-d) d, ax_add_left_neg,
          Int.add_zero, ← Int.sub_eq_add_neg]
      rwa [e] at hh
    exact ax_pos_sub_iff.mp hs
  have htm2 : -2 < t := by
    have hs : 0 < 2 + t := by
      have hh := ax_add_pos h2 h1
      have e : (1 + t + d) + (1 - d) = 2 + t := by
        rw [e1, Int.sub_eq_add_neg, ax_add_right_comm (1 + d) t (1 + -d),
          ax_add_right_comm 1 d (1 + -d), ← ax_add_assoc 1 1 (-d),
          show (1 + 1 : Int) = 2 from rfl, ax_add_assoc 2 (-d) d, ax_add_left_neg,
          Int.add_zero]
      rwa [e] at hh
    exact ax_pos_sub_iff.mp (by
      rw [Int.sub_eq_add_neg, ax_neg_neg, ax_add_comm t 2]; exact hs)
  exact ⟨hd1, hdm1, ht2, htm2⟩

theorem schur_margin_product_identity (t d : Int) :
    (1 + t + d) * (1 - t + d) = (1 + d) * (1 + d) - t * t := by
  have e1 : 1 + t + d = (1 + d) + t := by
    rw [ax_add_assoc, ax_add_comm t d, ← ax_add_assoc]
  have e2 : 1 - t + d = (1 + d) - t := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ax_add_assoc, ax_add_comm (-t) d,
      ← ax_add_assoc]
  rw [e1, e2, ax_add_mul_sub_sq]

theorem schur_curl_disk_of_margins (a b : Int)
    (hm : 0 < 1 - (a * a + b * b) ∧ 0 < 1 + 2 * a + (a * a + b * b) ∧
      0 < 1 - 2 * a + (a * a + b * b)) : a * a + b * b < 1 :=
  ax_pos_sub_iff.mp hm.1

theorem schur_margins_of_curl_disk_m1 (a b : Int) (h : a * a + b * b < 1) :
    0 < 1 - (a * a + b * b) :=
  ax_pos_sub_iff.mpr h

theorem schur_margins_of_curl_disk_m2 (a b : Int) (hd : a * a + b * b < 1) :
    0 < 1 + 2 * a + (a * a + b * b) := by
  have e : (a + 1) * (a + 1) + b * b = 1 + 2 * a + (a * a + b * b) := by
    rw [ax_sq_add, ax_mul_one, Int.one_mul, Int.one_mul, ← ax_two_mul a,
      ax_add_right_comm (a * a) (2 * a) 1, ax_add_comm (a * a) 1,
      ax_add_right_comm 1 (a * a) (2 * a), ax_add_assoc (1 + 2 * a) (a * a) (b * b)]
  rw [← e]
  by_cases h : a + 1 = 0
  · have ha1 : a = -1 := by
      have h' : 1 + a = 0 := by rw [ax_add_comm]; exact h
      exact (ax_neg_eq_of_add_eq_zero h').symm
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, Int.mul_zero, Int.add_zero, ha1, ax_neg_mul_neg, Int.one_mul] at hd
      exact ax_not_lt_of_ge (ax_le_refl 1) hd
    exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg (a + 1)) (ax_sq_pos_of_ne_zero hb)
  · exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero h) (ax_sq_nonneg b)

theorem schur_margins_of_curl_disk_m3 (a b : Int) (hd : a * a + b * b < 1) :
    0 < 1 - 2 * a + (a * a + b * b) := by
  have e : (1 - a) * (1 - a) + b * b = 1 - 2 * a + (a * a + b * b) := by
    rw [ax_sq_sub, Int.one_mul, Int.one_mul, ax_mul_one, ← ax_two_mul a, ax_add_assoc]
  rw [← e]
  by_cases h : 1 - a = 0
  · have ha1 : a = 1 := by
      rw [Int.sub_eq_add_neg] at h
      have h2 := ax_neg_eq_of_add_eq_zero h
      rw [← ax_neg_neg a, ← h2, ax_neg_neg]
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, Int.mul_zero, Int.add_zero, ha1, Int.one_mul] at hd
      exact ax_not_lt_of_ge (ax_le_refl 1) hd
    exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg (1 - a)) (ax_sq_pos_of_ne_zero hb)
  · exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero h) (ax_sq_nonneg b)

theorem schur_boundary_not_stable (t d : Int) (hd : 1 ≤ d)
    (hm : 0 < 1 - d ∧ 0 < 1 + t + d ∧ 0 < 1 - t + d) : False :=
  ax_not_lt_of_ge hd (ax_pos_sub_iff.mp hm.1)

/-! ### Cancellation lemmas and shear SOS -/

theorem ax_sub_self_eq (a : Int) : a - a = 0 := by
  rw [Int.sub_eq_add_neg, ax_add_right_neg]

theorem axNat_mul_eq_zero : ∀ {a b : Nat}, a * b = 0 → a = 0 ∨ b = 0
  | 0, _, _ => Or.inl rfl
  | Nat.succ _, 0, _ => Or.inr rfl
  | Nat.succ a, Nat.succ b, h => by
      rw [Nat.mul_succ, Nat.succ_mul, Nat.add_succ] at h
      cases h

theorem ax_neg_eq_zero_iff (a : Int) : -a = 0 ↔ a = 0 :=
  ⟨fun h => (ax_neg_neg a).symm.trans (congrArg Neg.neg h), fun h => congrArg Neg.neg h⟩

theorem ax_mul_eq_zero : ∀ {a b : Int}, a * b = 0 → a = 0 ∨ b = 0
  | Int.ofNat n, Int.ofNat m, h => by
      have h' : ((n : Nat) : Int) * ((m : Nat) : Int) = 0 := h
      rw [← Int.natCast_mul] at h'
      have h := h'
      have hh : n * m = 0 := congrArg Int.toNat h
      cases axNat_mul_eq_zero hh with
      | inl hn => subst hn; exact Or.inl rfl
      | inr hm => subst hm; exact Or.inr rfl
  | Int.ofNat n, Int.negSucc m, h => by
      cases n with
      | zero => exact Or.inl rfl
      | succ n' =>
          have h' : ((Nat.succ n' : Nat) : Int) * Int.negSucc m = 0 := h
          rw [Int.ofNat_mul_negSucc] at h'
          have h := h'
          have hX : Nat.succ n' * Nat.succ m = 0 := by
            have hh := congrArg Int.toNat ((ax_neg_eq_zero_iff _).mp h)
            exact hh
          cases axNat_mul_eq_zero hX with
          | inl h0 => cases h0
          | inr h0 => cases h0
  | Int.negSucc n, Int.ofNat m, h => by
      cases m with
      | zero => exact Or.inr rfl
      | succ m' =>
          have h' : Int.negSucc n * ((Nat.succ m' : Nat) : Int) = 0 := h
          rw [Int.negSucc_mul_ofNat] at h'
          have h := h'
          have hX : Nat.succ n * Nat.succ m' = 0 := by
            have hh := congrArg Int.toNat ((ax_neg_eq_zero_iff _).mp h)
            exact hh
          cases axNat_mul_eq_zero hX with
          | inl h0 => cases h0
          | inr h0 => cases h0
  | Int.negSucc n, Int.negSucc m, h => by
      rw [Int.negSucc_mul_negSucc, ← Int.natCast_mul] at h
      have hX : Nat.succ n * Nat.succ m = 0 := congrArg Int.toNat h
      cases axNat_mul_eq_zero hX with
      | inl h0 => cases h0
      | inr h0 => cases h0

theorem ax_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  rw [Int.sub_eq_add_neg] at h
  have h1 := ax_neg_eq_of_add_eq_zero h
  have h2 := congrArg Neg.neg h1
  rw [ax_neg_neg] at h2
  exact h2.trans (ax_neg_neg b)

theorem ax_mul_cancel_left {p a b : Int} (hp : p ≠ 0) (h : p * a = p * b) : a = b := by
  have h0 : p * (a - b) = 0 := by rw [ax_mul_sub, h, ax_sub_self_eq]
  cases ax_mul_eq_zero h0 with
  | inl hp0 => exact (hp hp0).elim
  | inr hab => exact ax_eq_of_sub_eq_zero hab

theorem ax_shear_sos (s M x y : Int) :
    (3 * x - 2 * s * y) * (3 * x - 2 * s * y) + (9 * M - 16 * s * s) * (y * y) =
      3 * (3 * (x * x) - 4 * s * x * y + (3 * M - 4 * s * s) * (y * y)) := by
  have eSS : (4 : Int) * ((s * s) * (y * y)) + -((16 : Int) * ((s * s) * (y * y))) =
      -((12 : Int) * ((s * s) * (y * y))) := by
    rw [show (16 : Int) * ((s * s) * (y * y)) =
      (4 : Int) * ((s * s) * (y * y)) + (12 : Int) * ((s * s) * (y * y)) from by
      rw [show (16 : Int) = (4 : Int) + 12 from rfl, ax_add_mul],
      ax_neg_add, ← ax_add_assoc ((4 : Int) * ((s * s) * (y * y)))
        (-((4 : Int) * ((s * s) * (y * y)))) (-((12 : Int) * ((s * s) * (y * y)))),
      ax_add_right_neg, ax_zero_add]
  rw [ax_sq_sub, ax_mul_sqd_gen 3 3 x, show (3 : Int) * 3 = 9 from rfl,
    ax_mul_four_swap 3 x (2 * s) y, ← ax_mul_assoc 3 2 s, show (3 : Int) * 2 = 6 from rfl,
    ax_mul_four_swap (2 * s) y 3 x, ax_mul_right_comm 2 s 3, show (2 : Int) * 3 = 6 from rfl,
    ax_mul_comm y x, ← ax_two_mul ((6 * s) * (x * y)), ← ax_two_mul_left2 (6 * s) (x * y),
    ← ax_mul_assoc 2 6 s, show (2 : Int) * 6 = 12 from rfl, ax_mul_assoc 12 s (x * y),
    ax_mul_sqd_gen (2 * s) (2 * s) y, ax_mul_sqd_gen 2 2 s, show (2 : Int) * 2 = 4 from rfl,
    ax_mul_assoc 4 (s * s) (y * y),
    ax_mul_add, ax_mul_sub, ← ax_mul_assoc 3 3 (x * x), show (3 : Int) * 3 = 9 from rfl,
    ← ax_mul_assoc 3 ((4 * s) * x) y, ← ax_mul_assoc 3 (4 * s) x, ← ax_mul_assoc 3 4 s,
    show (3 : Int) * 4 = 12 from rfl, ax_mul_assoc (12 * s) x y, ax_mul_assoc 12 s (x * y),
    ← ax_mul_assoc 3 (3 * M - 4 * s * s) (y * y), ax_mul_sub, ax_sub_mul (3 * (3 * M)) (3 * (4 * s * s)) (y * y),
    ← ax_mul_assoc 3 3 M, show (3 : Int) * 3 = 9 from rfl, ax_mul_assoc 9 M (y * y),
    ← ax_mul_assoc 3 (4 * s) s, ← ax_mul_assoc 3 4 s, show (3 : Int) * 4 = 12 from rfl,
    ax_mul_assoc (12 * s) s (y * y), ax_mul_assoc 12 s (s * (y * y)),
    ← ax_mul_assoc s s (y * y),
    ax_sub_mul, ax_mul_assoc 9 M (y * y), ax_mul_assoc (16 * s) s (y * y),
    ax_mul_assoc 16 s (s * (y * y)), ← ax_mul_assoc s s (y * y)]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    ax_add_swap ((9 : Int) * (x * x) + -((12 : Int) * (s * (x * y))))
      ((4 : Int) * ((s * s) * (y * y))) ((9 : Int) * (M * (y * y)))
      (-((16 : Int) * ((s * s) * (y * y)))),
    eSS, ax_add_assoc ((9 : Int) * (x * x) + -((12 : Int) * (s * (x * y))))
      ((9 : Int) * (M * (y * y))) (-((12 : Int) * ((s * s) * (y * y)))),
    ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]

theorem ax_mul_neg_of_pos_of_neg {p q : Int} (hp : 0 < p) (hq : q < 0) : p * q < 0 := by
  have h1 : 0 < p * (-q) := ax_mul_pos hp (ax_pos_neg_of_neg_lt hq)
  rw [ax_mul_neg] at h1
  exact ax_neg_lt_of_pos_neg h1

theorem ax_pos_three : (0 : Int) < 3 := Int.NonNeg.mk 2

theorem ax_pos_nine : (0 : Int) < 9 := Int.NonNeg.mk 8

/-! ### Axiom-free reflected Horner commutative ring normalizer over `Int` -/

inductive Cmp where
  | lt
  | eq
  | gt

def natCmp : Nat → Nat → Cmp
  | 0, 0 => Cmp.eq
  | 0, Nat.succ _ => Cmp.lt
  | Nat.succ _, 0 => Cmp.gt
  | Nat.succ a, Nat.succ b => natCmp a b

theorem natCmp_eq : ∀ {a b : Nat}, natCmp a b = Cmp.eq → a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => by cases h
  | Nat.succ _, 0, h => by cases h
  | Nat.succ a, Nat.succ b, h => congrArg Nat.succ (natCmp_eq h)

def envAt : List Int → Nat → Int
  | [], 0 => 0
  | [], Nat.succ _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ i => envAt xs i

inductive HPoly where
  | const : Int → HPoly
  | split : Nat → HPoly → HPoly → HPoly

def evalH (env : Nat → Int) : HPoly → Int
  | HPoly.const c => c
  | HPoly.split v p0 p1 => evalH env p0 + env v * evalH env p1

def mkSplit (v : Nat) (p0 p1 : HPoly) : HPoly :=
  match p1 with
  | HPoly.const (Int.ofNat 0) => p0
  | HPoly.const (Int.ofNat (Nat.succ k)) => HPoly.split v p0 (HPoly.const (Int.ofNat (Nat.succ k)))
  | HPoly.const (Int.negSucc k) => HPoly.split v p0 (HPoly.const (Int.negSucc k))
  | HPoly.split v2 q0 q1 => HPoly.split v p0 (HPoly.split v2 q0 q1)

theorem evalH_mkSplit (env : Nat → Int) (v : Nat) (p0 p1 : HPoly) :
    evalH env (mkSplit v p0 p1) = evalH env p0 + env v * evalH env p1 := by
  cases p1 with
  | const c =>
      cases c with
      | ofNat n =>
          cases n with
          | zero =>
              show evalH env p0 = evalH env p0 + env v * 0
              rw [Int.mul_zero, Int.add_zero]
          | succ k => rfl
      | negSucc k => rfl
  | split v2 q0 q1 => rfl

def negH : HPoly → HPoly
  | HPoly.const c => HPoly.const (-c)
  | HPoly.split v p0 p1 => mkSplit v (negH p0) (negH p1)

theorem evalH_negH (env : Nat → Int) :
    ∀ p : HPoly, evalH env (negH p) = -(evalH env p)
  | HPoly.const _ => rfl
  | HPoly.split v p0 p1 => by
      show evalH env (mkSplit v (negH p0) (negH p1)) = -(evalH env p0 + env v * evalH env p1)
      rw [evalH_mkSplit, evalH_negH env p0, evalH_negH env p1, ax_mul_neg, ax_neg_add]

def addConstH (c : Int) : HPoly → HPoly
  | HPoly.const c2 => HPoly.const (c + c2)
  | HPoly.split v p0 p1 => HPoly.split v (addConstH c p0) p1

theorem evalH_addConstH (env : Nat → Int) (c : Int) :
    ∀ p : HPoly, evalH env (addConstH c p) = c + evalH env p
  | HPoly.const _ => rfl
  | HPoly.split v p0 p1 => by
      show evalH env (addConstH c p0) + env v * evalH env p1 =
        c + (evalH env p0 + env v * evalH env p1)
      rw [evalH_addConstH env c p0, ax_add_assoc]

def addHSplit (v1 : Nat) (p0 p1 : HPoly) (addP0 addP1 : HPoly → HPoly) : HPoly → HPoly
  | HPoly.const c => HPoly.split v1 (addConstH c p0) p1
  | HPoly.split v2 q0 q1 =>
      match natCmp v1 v2 with
      | Cmp.lt => mkSplit v1 (addP0 (HPoly.split v2 q0 q1)) p1
      | Cmp.gt => mkSplit v2 (addHSplit v1 p0 p1 addP0 addP1 q0) q1
      | Cmp.eq => mkSplit v1 (addP0 q0) (addP1 q1)

theorem evalH_addHSplit (env : Nat → Int) (v1 : Nat) (p0 p1 : HPoly)
    (addP0 addP1 : HPoly → HPoly)
    (h0 : ∀ q, evalH env (addP0 q) = evalH env p0 + evalH env q)
    (h1 : ∀ q, evalH env (addP1 q) = evalH env p1 + evalH env q) :
    ∀ q : HPoly, evalH env (addHSplit v1 p0 p1 addP0 addP1 q) =
      (evalH env p0 + env v1 * evalH env p1) + evalH env q
  | HPoly.const c => by
      show evalH env (addConstH c p0) + env v1 * evalH env p1 =
        (evalH env p0 + env v1 * evalH env p1) + c
      rw [evalH_addConstH, ax_add_comm c (evalH env p0), ax_add_assoc,
        ax_add_comm c (env v1 * evalH env p1), ← ax_add_assoc]
  | HPoly.split v2 q0 q1 => by
      cases hc : natCmp v1 v2
      · show evalH env (match natCmp v1 v2 with
            | Cmp.lt => mkSplit v1 (addP0 (HPoly.split v2 q0 q1)) p1
            | Cmp.gt => mkSplit v2 (addHSplit v1 p0 p1 addP0 addP1 q0) q1
            | Cmp.eq => mkSplit v1 (addP0 q0) (addP1 q1)) =
          (evalH env p0 + env v1 * evalH env p1) + evalH env (HPoly.split v2 q0 q1)
        rw [hc, evalH_mkSplit, h0, ax_add_assoc, ax_add_comm (evalH env (HPoly.split v2 q0 q1)),
          ← ax_add_assoc]
      · have hv : v1 = v2 := natCmp_eq hc
        show evalH env (match natCmp v1 v2 with
            | Cmp.lt => mkSplit v1 (addP0 (HPoly.split v2 q0 q1)) p1
            | Cmp.gt => mkSplit v2 (addHSplit v1 p0 p1 addP0 addP1 q0) q1
            | Cmp.eq => mkSplit v1 (addP0 q0) (addP1 q1)) =
          (evalH env p0 + env v1 * evalH env p1) + (evalH env q0 + env v2 * evalH env q1)
        rw [hc, evalH_mkSplit, h0, h1, ← hv, ax_mul_add, ax_add_assoc,
          ax_add_left_comm (evalH env q0) (env v1 * evalH env p1), ← ax_add_assoc, ← ax_add_assoc]
      · show evalH env (match natCmp v1 v2 with
            | Cmp.lt => mkSplit v1 (addP0 (HPoly.split v2 q0 q1)) p1
            | Cmp.gt => mkSplit v2 (addHSplit v1 p0 p1 addP0 addP1 q0) q1
            | Cmp.eq => mkSplit v1 (addP0 q0) (addP1 q1)) =
          (evalH env p0 + env v1 * evalH env p1) + (evalH env q0 + env v2 * evalH env q1)
        rw [hc, evalH_mkSplit, evalH_addHSplit env v1 p0 p1 addP0 addP1 h0 h1 q0, ax_add_assoc]

def addH : HPoly → HPoly → HPoly
  | HPoly.const c => addConstH c
  | HPoly.split v1 p0 p1 => addHSplit v1 p0 p1 (addH p0) (addH p1)

theorem evalH_addH (env : Nat → Int) :
    ∀ p q : HPoly, evalH env (addH p q) = evalH env p + evalH env q
  | HPoly.const c, q => evalH_addConstH env c q
  | HPoly.split v1 p0 p1, q =>
      evalH_addHSplit env v1 p0 p1 (addH p0) (addH p1) (evalH_addH env p0) (evalH_addH env p1) q

def scaleH (c : Int) : HPoly → HPoly
  | HPoly.const c2 => HPoly.const (c * c2)
  | HPoly.split v p0 p1 => mkSplit v (scaleH c p0) (scaleH c p1)

theorem evalH_scaleH (env : Nat → Int) (c : Int) :
    ∀ p : HPoly, evalH env (scaleH c p) = c * evalH env p
  | HPoly.const _ => rfl
  | HPoly.split v p0 p1 => by
      show evalH env (mkSplit v (scaleH c p0) (scaleH c p1)) =
        c * (evalH env p0 + env v * evalH env p1)
      rw [evalH_mkSplit, evalH_scaleH env c p0, evalH_scaleH env c p1, ax_mul_add, ax_mul_left_comm]

def mulHSplit (v1 : Nat) (p0 p1 : HPoly) (mulP0 mulP1 : HPoly → HPoly) : HPoly → HPoly
  | HPoly.const c => scaleH c (HPoly.split v1 p0 p1)
  | HPoly.split v2 q0 q1 =>
      match natCmp v1 v2 with
      | Cmp.lt => mkSplit v1 (mulP0 (HPoly.split v2 q0 q1)) (mulP1 (HPoly.split v2 q0 q1))
      | Cmp.gt => mkSplit v2 (mulHSplit v1 p0 p1 mulP0 mulP1 q0) (mulHSplit v1 p0 p1 mulP0 mulP1 q1)
      | Cmp.eq =>
          addH (mulP0 (HPoly.split v2 q0 q1))
            (mkSplit v1 (HPoly.const 0) (mulP1 (HPoly.split v2 q0 q1)))

theorem evalH_mulHSplit (env : Nat → Int) (v1 : Nat) (p0 p1 : HPoly)
    (mulP0 mulP1 : HPoly → HPoly)
    (h0 : ∀ q, evalH env (mulP0 q) = evalH env p0 * evalH env q)
    (h1 : ∀ q, evalH env (mulP1 q) = evalH env p1 * evalH env q) :
    ∀ q : HPoly, evalH env (mulHSplit v1 p0 p1 mulP0 mulP1 q) =
      (evalH env p0 + env v1 * evalH env p1) * evalH env q
  | HPoly.const c => by
      show evalH env (scaleH c (HPoly.split v1 p0 p1)) =
        (evalH env p0 + env v1 * evalH env p1) * c
      rw [evalH_scaleH, ax_mul_comm]
      rfl
  | HPoly.split v2 q0 q1 => by
      cases hc : natCmp v1 v2
      · show evalH env (match natCmp v1 v2 with
            | Cmp.lt => mkSplit v1 (mulP0 (HPoly.split v2 q0 q1)) (mulP1 (HPoly.split v2 q0 q1))
            | Cmp.gt => mkSplit v2 (mulHSplit v1 p0 p1 mulP0 mulP1 q0) (mulHSplit v1 p0 p1 mulP0 mulP1 q1)
            | Cmp.eq =>
                addH (mulP0 (HPoly.split v2 q0 q1))
                  (mkSplit v1 (HPoly.const 0) (mulP1 (HPoly.split v2 q0 q1)))) =
          (evalH env p0 + env v1 * evalH env p1) * evalH env (HPoly.split v2 q0 q1)
        rw [hc, evalH_mkSplit, h0, h1, ax_add_mul, ax_mul_assoc]
      · show evalH env (match natCmp v1 v2 with
            | Cmp.lt => mkSplit v1 (mulP0 (HPoly.split v2 q0 q1)) (mulP1 (HPoly.split v2 q0 q1))
            | Cmp.gt => mkSplit v2 (mulHSplit v1 p0 p1 mulP0 mulP1 q0) (mulHSplit v1 p0 p1 mulP0 mulP1 q1)
            | Cmp.eq =>
                addH (mulP0 (HPoly.split v2 q0 q1))
                  (mkSplit v1 (HPoly.const 0) (mulP1 (HPoly.split v2 q0 q1)))) =
          (evalH env p0 + env v1 * evalH env p1) * evalH env (HPoly.split v2 q0 q1)
        rw [hc, evalH_addH, evalH_mkSplit, h0, h1]
        show evalH env p0 * evalH env (HPoly.split v2 q0 q1) +
            (0 + env v1 * (evalH env p1 * evalH env (HPoly.split v2 q0 q1))) =
          (evalH env p0 + env v1 * evalH env p1) * evalH env (HPoly.split v2 q0 q1)
        rw [ax_zero_add, ax_add_mul, ax_mul_assoc]
      · show evalH env (match natCmp v1 v2 with
            | Cmp.lt => mkSplit v1 (mulP0 (HPoly.split v2 q0 q1)) (mulP1 (HPoly.split v2 q0 q1))
            | Cmp.gt => mkSplit v2 (mulHSplit v1 p0 p1 mulP0 mulP1 q0) (mulHSplit v1 p0 p1 mulP0 mulP1 q1)
            | Cmp.eq =>
                addH (mulP0 (HPoly.split v2 q0 q1))
                  (mkSplit v1 (HPoly.const 0) (mulP1 (HPoly.split v2 q0 q1)))) =
          (evalH env p0 + env v1 * evalH env p1) * (evalH env q0 + env v2 * evalH env q1)
        rw [hc, evalH_mkSplit, evalH_mulHSplit env v1 p0 p1 mulP0 mulP1 h0 h1 q0,
          evalH_mulHSplit env v1 p0 p1 mulP0 mulP1 h0 h1 q1, ax_mul_add, ax_mul_left_comm]

def mulH : HPoly → HPoly → HPoly
  | HPoly.const c => scaleH c
  | HPoly.split v1 p0 p1 => mulHSplit v1 p0 p1 (mulH p0) (mulH p1)

theorem evalH_mulH (env : Nat → Int) :
    ∀ p q : HPoly, evalH env (mulH p q) = evalH env p * evalH env q
  | HPoly.const c, q => evalH_scaleH env c q
  | HPoly.split v1 p0 p1, q =>
      evalH_mulHSplit env v1 p0 p1 (mulH p0) (mulH p1) (evalH_mulH env p0) (evalH_mulH env p1) q

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def evalPExpr (env : Nat → Int) : PExpr → Int
  | PExpr.const c => c
  | PExpr.var i => env i
  | PExpr.add a b => evalPExpr env a + evalPExpr env b
  | PExpr.sub a b => evalPExpr env a - evalPExpr env b
  | PExpr.neg a => -(evalPExpr env a)
  | PExpr.mul a b => evalPExpr env a * evalPExpr env b

def normH : PExpr → HPoly
  | PExpr.const c => HPoly.const c
  | PExpr.var i => HPoly.split i (HPoly.const 0) (HPoly.const 1)
  | PExpr.add a b => addH (normH a) (normH b)
  | PExpr.sub a b => addH (normH a) (negH (normH b))
  | PExpr.neg a => negH (normH a)
  | PExpr.mul a b => mulH (normH a) (normH b)

theorem evalH_normH (env : Nat → Int) :
    ∀ e : PExpr, evalH env (normH e) = evalPExpr env e
  | PExpr.const _ => rfl
  | PExpr.var i => by
      show 0 + env i * 1 = env i
      rw [ax_mul_one, ax_zero_add]
  | PExpr.add a b => by
      show evalH env (addH (normH a) (normH b)) = evalPExpr env a + evalPExpr env b
      rw [evalH_addH, evalH_normH env a, evalH_normH env b]
  | PExpr.sub a b => by
      show evalH env (addH (normH a) (negH (normH b))) = evalPExpr env a - evalPExpr env b
      rw [evalH_addH, evalH_negH, evalH_normH env a, evalH_normH env b, Int.sub_eq_add_neg]
  | PExpr.neg a => by
      show evalH env (negH (normH a)) = -(evalPExpr env a)
      rw [evalH_negH, evalH_normH env a]
  | PExpr.mul a b => by
      show evalH env (mulH (normH a) (normH b)) = evalPExpr env a * evalPExpr env b
      rw [evalH_mulH, evalH_normH env a, evalH_normH env b]

theorem pexpr_eq (env : Nat → Int) (e1 e2 : PExpr)
    (h : normH (PExpr.sub e1 e2) = HPoly.const 0) :
    evalPExpr env e1 = evalPExpr env e2 := by
  have he := evalH_normH env (PExpr.sub e1 e2)
  rw [h] at he
  exact ax_eq_of_sub_eq_zero he.symm

/-! ### Explicit `2x2` matrix algebra and rotational curl theorems -/

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

def Mat2.scale (k : Int) (M : Mat2) : Mat2 :=
  ⟨k * M.a11, k * M.a12, k * M.a21, k * M.a22⟩

def Mat2.transpose (M : Mat2) : Mat2 :=
  ⟨M.a11, M.a21, M.a12, M.a22⟩

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩

def Mat2.sub (A B : Mat2) : Mat2 :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

def Mat2.trace (M : Mat2) : Int := M.a11 + M.a22

def Mat2.det (M : Mat2) : Int := M.a11 * M.a22 - M.a12 * M.a21

def Mat2.curl (a b : Int) : Mat2 := ⟨a, -b, b, a⟩

def Mat2.shearScaled (a s : Int) : Mat2 := ⟨a, s, 0, a⟩

theorem curl_transpose_mul_eq_scale_id (a b : Int) :
    (Mat2.curl a b).transpose.mul (Mat2.curl a b) = Mat2.scale (a * a + b * b) Mat2.id := by
  show Mat2.mk (a * a + b * b) (a * (-b) + b * a) ((-b) * a + a * b) ((-b) * (-b) + a * a) =
    Mat2.mk ((a * a + b * b) * 1) ((a * a + b * b) * 0) ((a * a + b * b) * 0) ((a * a + b * b) * 1)
  rw [ax_mul_one, Int.mul_zero, ax_mul_neg, ax_neg_mul, ax_neg_mul_neg,
    ax_mul_comm b a, ax_add_left_neg, ax_add_comm (b * b) (a * a)]

theorem curl_mul_transpose_eq_scale_id (a b : Int) :
    (Mat2.curl a b).mul (Mat2.curl a b).transpose = Mat2.scale (a * a + b * b) Mat2.id := by
  show Mat2.mk (a * a + (-b) * (-b)) (a * b + (-b) * a) (b * a + a * (-b)) (b * b + a * a) =
    Mat2.mk ((a * a + b * b) * 1) ((a * a + b * b) * 0) ((a * a + b * b) * 0) ((a * a + b * b) * 1)
  have h1 : a * a + (-b) * (-b) = (a * a + b * b) * 1 := by
    rw [ax_neg_mul_neg, ax_mul_one]
  have h2 : a * b + (-b) * a = (a * a + b * b) * 0 := by
    rw [Int.mul_zero, ax_neg_mul, ax_mul_comm b a, ax_add_right_neg]
  have h3 : b * a + a * (-b) = (a * a + b * b) * 0 := by
    rw [Int.mul_zero, ax_mul_neg, ax_mul_comm b a, ax_add_right_neg]
  have h4 : b * b + a * a = (a * a + b * b) * 1 := by
    rw [ax_add_comm, ax_mul_one]
  rw [h1, h2, h3, h4]

theorem curl_is_normal (a b : Int) :
    (Mat2.curl a b).transpose.mul (Mat2.curl a b) =
      (Mat2.curl a b).mul (Mat2.curl a b).transpose := by
  rw [curl_transpose_mul_eq_scale_id, curl_mul_transpose_eq_scale_id]

theorem curl_trace_det (a b : Int) :
    (Mat2.curl a b).trace = 2 * a ∧ (Mat2.curl a b).det = a * a + b * b := by
  refine ⟨(ax_two_mul a).symm, ?_⟩
  show a * a - (-b) * b = a * a + b * b
  rw [ax_neg_mul, Int.sub_eq_add_neg, ax_neg_neg]

theorem curl_scaled_lyapunov_matrix (q a b : Int) :
    Mat2.sub (Mat2.scale (q * q) Mat2.id) ((Mat2.curl a b).transpose.mul (Mat2.curl a b)) =
      Mat2.scale (q * q - (a * a + b * b)) Mat2.id := by
  rw [curl_transpose_mul_eq_scale_id]
  show Mat2.mk ((q * q) * 1 - (a * a + b * b) * 1) ((q * q) * 0 - (a * a + b * b) * 0)
      ((q * q) * 0 - (a * a + b * b) * 0) ((q * q) * 1 - (a * a + b * b) * 1) =
    Mat2.mk ((q * q - (a * a + b * b)) * 1) ((q * q - (a * a + b * b)) * 0)
      ((q * q - (a * a + b * b)) * 0) ((q * q - (a * a + b * b)) * 1)
  rw [ax_mul_one, ax_mul_one, ax_mul_one, Int.mul_zero, Int.mul_zero, Int.mul_zero, ax_sub_zero]

theorem curl_scaled_energy_decay {q a b x y : Int} (hd : a * a + b * b < q * q)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) <
      q * q * (x * x + y * y) := by
  have hS : 0 < x * x + y * y := by
    cases hxy with
    | inl hx => exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hx) (ax_sq_nonneg y)
    | inr hy => exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg x) (ax_sq_pos_of_ne_zero hy)
  rw [curl_energy_identity]
  exact ax_mul_lt_mul_of_pos_right hd hS

theorem curl_scaled_energy_neutral {q a b x y : Int} (hd : a * a + b * b = q * q) :
    (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) =
      q * q * (x * x + y * y) := by
  rw [curl_energy_identity, hd]

theorem curl_scaled_energy_growth {q a b x y : Int} (hd : q * q < a * a + b * b)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    q * q * (x * x + y * y) <
      (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) := by
  have hS : 0 < x * x + y * y := by
    cases hxy with
    | inl hx => exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hx) (ax_sq_nonneg y)
    | inr hy => exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg x) (ax_sq_pos_of_ne_zero hy)
  rw [curl_energy_identity]
  exact ax_mul_lt_mul_of_pos_right hd hS

theorem curl_scaled_lyapunov_identity (q a b x y : Int) :
    q * q * (x * x + y * y) -
        ((a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y)) =
      (q * q - (a * a + b * b)) * (x * x + y * y) := by
  rw [curl_energy_identity, ax_sub_mul]

/-! ### Full `2x2` Sylvester IFF characterization -/

theorem sylvester2_pd_iff {a b c : Int} (ha : 0 < a) :
    (∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ↔
      0 < a * c - b * b := by
  constructor
  · intro hpd
    have hne : b ≠ 0 ∨ -a ≠ 0 := Or.inr (fun h0 => by
      have ha0 : a = 0 := (ax_neg_eq_zero_iff a).mp h0
      rw [ha0] at ha
      exact ax_not_lt_of_ge (ax_le_refl 0) ha)
    have hval := hpd b (-a) hne
    rw [ax_pow_two, ax_pow_two] at hval
    have hid : a * (b * b) + 2 * b * b * (-a) + c * ((-a) * (-a)) = a * (a * c - b * b) := by
      let env := envAt [a, b, c]
      exact pexpr_eq env
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
          (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 1))
            (PExpr.neg (PExpr.var 0))))
          (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.neg (PExpr.var 0)) (PExpr.neg (PExpr.var 0)))))
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2))
          (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
        rfl
    rw [hid] at hval
    exact ax_pos_of_mul_pos_left ha hval
  · intro hdet x y hxy
    exact sylvester2_pos ha hdet hxy

/-! ### Cleared-denominator Schur-Cohn triangle & rational/complex root localization -/

theorem schur_scaled_pos_den {q t d : Int}
    (h1 : 0 < q - d) (h2 : 0 < q + t + d) (h3 : 0 < q - t + d) : 0 < q := by
  have hsum : 0 < (q + t + d) + (q - t + d) + 2 * (q - d) :=
    ax_add_pos (ax_add_pos h2 h3) (ax_mul_pos (ax_pos_ofNat_succ 1) h1)
  have hid : (q + t + d) + (q - t + d) + 2 * (q - d) = 4 * q := by
    let env := envAt [q, t, d]
    exact pexpr_eq env
      (PExpr.add (PExpr.add
          (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
          (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)))
        (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 0) (PExpr.var 2))))
      (PExpr.mul (PExpr.const 4) (PExpr.var 0))
      rfl
  rw [hid] at hsum
  exact ax_pos_of_mul_pos_left (ax_pos_ofNat_succ 3) hsum

theorem schur_scaled_bounds {q t d : Int}
    (h1 : 0 < q - d) (h2 : 0 < q + t + d) (h3 : 0 < q - t + d) :
    d < q ∧ -q < d ∧ t < 2 * q ∧ -2 * q < t := by
  have hd1 : d < q := ax_pos_sub_iff.mp h1
  have hdm : -q < d := by
    have hs : 0 < (q + t + d) + (q - t + d) := ax_add_pos h2 h3
    have hid : (q + t + d) + (q - t + d) = 2 * (d - (-q)) := by
      let env := envAt [q, t, d]
      exact pexpr_eq env
        (PExpr.add (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
          (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)))
        (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 2) (PExpr.neg (PExpr.var 0))))
        rfl
    rw [hid] at hs
    exact ax_pos_sub_iff.mp (ax_pos_of_mul_pos_left (ax_pos_ofNat_succ 1) hs)
  have ht2 : t < 2 * q := by
    have hs : 0 < (q - t + d) + (q - d) := ax_add_pos h3 h1
    have hid : (q - t + d) + (q - d) = 2 * q - t := by
      let env := envAt [q, t, d]
      exact pexpr_eq env
        (PExpr.add (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
          (PExpr.sub (PExpr.var 0) (PExpr.var 2)))
        (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.var 1))
        rfl
    rw [hid] at hs
    exact ax_pos_sub_iff.mp hs
  have htm2 : -2 * q < t := by
    have hs : 0 < (q + t + d) + (q - d) := ax_add_pos h2 h1
    have hid : (q + t + d) + (q - d) = t - (-2 * q) := by
      let env := envAt [q, t, d]
      exact pexpr_eq env
        (PExpr.add (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
          (PExpr.sub (PExpr.var 0) (PExpr.var 2)))
        (PExpr.sub (PExpr.var 1) (PExpr.mul (PExpr.const (-2)) (PExpr.var 0)))
        rfl
    rw [hid] at hs
    exact ax_pos_sub_iff.mp hs
  exact ⟨hd1, hdm, ht2, htm2⟩

theorem schur_scaled_margin_product (q t d : Int) :
    (q + t + d) * (q - t + d) = (q + d) * (q + d) - t * t := by
  let env := envAt [q, t, d]
  exact pexpr_eq env
    (PExpr.mul
      (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
      (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)))
    (PExpr.sub
      (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.add (PExpr.var 0) (PExpr.var 2)))
      (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
    rfl

theorem schur_scaled_poly_pos_ge_one {q t d p k : Int}
    (h1 : 0 < q - d) (h2 : 0 < q + t + d) (h3 : 0 < q - t + d)
    (hk : 0 < k) (hpk : k ≤ p) :
    0 < q * (p * p) - t * p * k + d * (k * k) := by
  have hq : 0 < q := schur_scaled_pos_den h1 h2 h3
  have hb := schur_scaled_bounds h1 h2 h3
  have h2qt : 0 < 2 * q - t := ax_pos_sub_iff.mpr hb.2.2.1
  have hu : 0 ≤ p - k := ax_sub_nonneg_iff.mpr hpk
  have hid : q * (p * p) - t * p * k + d * (k * k) =
      (q - t + d) * (k * k) + (2 * q - t) * k * (p - k) + q * ((p - k) * (p - k)) := by
    let env := envAt [q, t, d, p, k]
    exact pexpr_eq env
      (PExpr.add
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 3) (PExpr.var 3)))
          (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.var 4)))
        (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 4) (PExpr.var 4))))
      (PExpr.add
        (PExpr.add
          (PExpr.mul (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
            (PExpr.mul (PExpr.var 4) (PExpr.var 4)))
          (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.var 1))
            (PExpr.var 4)) (PExpr.sub (PExpr.var 3) (PExpr.var 4))))
        (PExpr.mul (PExpr.var 0)
          (PExpr.mul (PExpr.sub (PExpr.var 3) (PExpr.var 4))
            (PExpr.sub (PExpr.var 3) (PExpr.var 4)))))
      rfl
  rw [hid]
  have ht1 : 0 < (q - t + d) * (k * k) := ax_mul_pos h3 (ax_mul_pos hk hk)
  have ht2 : 0 ≤ (2 * q - t) * k * (p - k) :=
    ax_mul_nonneg (ax_mul_nonneg (ax_nonneg_of_pos h2qt) (ax_nonneg_of_pos hk)) hu
  have ht3 : 0 ≤ q * ((p - k) * (p - k)) :=
    ax_mul_nonneg (ax_nonneg_of_pos hq) (ax_sq_nonneg (p - k))
  exact ax_add_pos_of_pos_of_nonneg (ax_add_pos_of_pos_of_nonneg ht1 ht2) ht3

theorem schur_scaled_poly_pos_le_neg_one {q t d p k : Int}
    (h1 : 0 < q - d) (h2 : 0 < q + t + d) (h3 : 0 < q - t + d)
    (hk : 0 < k) (hpk : p ≤ -k) :
    0 < q * (p * p) - t * p * k + d * (k * k) := by
  have hq : 0 < q := schur_scaled_pos_den h1 h2 h3
  have hb := schur_scaled_bounds h1 h2 h3
  have h2qt : 0 < 2 * q + t := by
    have htmp : 0 < t - (-2 * q) := ax_pos_sub_iff.mpr hb.2.2.2
    have hid0 : t - (-2 * q) = 2 * q + t := by
      let env := envAt [q, t]
      exact pexpr_eq env
        (PExpr.sub (PExpr.var 1) (PExpr.mul (PExpr.const (-2)) (PExpr.var 0)))
        (PExpr.add (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.var 1))
        rfl
    rwa [hid0] at htmp
  have hu : 0 ≤ -k - p := ax_sub_nonneg_iff.mpr hpk
  have hid : q * (p * p) - t * p * k + d * (k * k) =
      (q + t + d) * (k * k) + (2 * q + t) * k * (-k - p) + q * ((-k - p) * (-k - p)) := by
    let env := envAt [q, t, d, p, k]
    exact pexpr_eq env
      (PExpr.add
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 3) (PExpr.var 3)))
          (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.var 4)))
        (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 4) (PExpr.var 4))))
      (PExpr.add
        (PExpr.add
          (PExpr.mul (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
            (PExpr.mul (PExpr.var 4) (PExpr.var 4)))
          (PExpr.mul (PExpr.mul (PExpr.add (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.var 1))
            (PExpr.var 4)) (PExpr.sub (PExpr.neg (PExpr.var 4)) (PExpr.var 3))))
        (PExpr.mul (PExpr.var 0)
          (PExpr.mul (PExpr.sub (PExpr.neg (PExpr.var 4)) (PExpr.var 3))
            (PExpr.sub (PExpr.neg (PExpr.var 4)) (PExpr.var 3)))))
      rfl
  rw [hid]
  have ht1 : 0 < (q + t + d) * (k * k) := ax_mul_pos h2 (ax_mul_pos hk hk)
  have ht2 : 0 ≤ (2 * q + t) * k * (-k - p) :=
    ax_mul_nonneg (ax_mul_nonneg (ax_nonneg_of_pos h2qt) (ax_nonneg_of_pos hk)) hu
  have ht3 : 0 ≤ q * ((-k - p) * (-k - p)) :=
    ax_mul_nonneg (ax_nonneg_of_pos hq) (ax_sq_nonneg (-k - p))
  exact ax_add_pos_of_pos_of_nonneg (ax_add_pos_of_pos_of_nonneg ht1 ht2) ht3

theorem schur_scaled_rational_root_in_unit_disk {q t d p k : Int}
    (h1 : 0 < q - d) (h2 : 0 < q + t + d) (h3 : 0 < q - t + d)
    (hk : 0 < k) (hroot : q * (p * p) - t * p * k + d * (k * k) = 0) :
    -k < p ∧ p < k := by
  refine ⟨?_, ?_⟩
  · by_cases hlt : -k < p
    · exact hlt
    · exfalso
      have hpos := schur_scaled_poly_pos_le_neg_one h1 h2 h3 hk (ax_le_of_not_lt hlt)
      rw [hroot] at hpos
      exact ax_not_lt_of_ge (ax_le_refl 0) hpos
  · by_cases hlt : p < k
    · exact hlt
    · exfalso
      have hpos := schur_scaled_poly_pos_ge_one h1 h2 h3 hk (ax_le_of_not_lt hlt)
      rw [hroot] at hpos
      exact ax_not_lt_of_ge (ax_le_refl 0) hpos

theorem schur_scaled_complex_root_modulus_lt_one {q t d : Int}
    (hq : 0 < q) (h1 : 0 < q - d) (hdisc : t * t < 4 * q * d) :
    0 < d ∧ d < q := by
  have hqd : 0 < 4 * q * d := ax_lt_of_le_of_lt (ax_sq_nonneg t) hdisc
  have h4q : 0 < 4 * q := ax_mul_pos (ax_pos_ofNat_succ 3) hq
  exact ⟨ax_pos_of_mul_pos_left h4q hqd, ax_pos_sub_iff.mp h1⟩

theorem schur_curl_scaled_m2_identity (q a b : Int) :
    (q + a) * (q + a) + b * b = q * q + 2 * a * q + (a * a + b * b) := by
  let env := envAt [q, a, b]
  exact pexpr_eq env
    (PExpr.add (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 0) (PExpr.var 1)))
      (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
    (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0))
        (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 0)))
      (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    rfl

theorem schur_curl_scaled_m3_identity (q a b : Int) :
    (q - a) * (q - a) + b * b = q * q - 2 * a * q + (a * a + b * b) := by
  let env := envAt [q, a, b]
  exact pexpr_eq env
    (PExpr.add (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
      (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
    (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0))
        (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 0)))
      (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    rfl

theorem schur_curl_scaled_margins_iff (q a b : Int) :
    (0 < q * q - (a * a + b * b) ∧
      0 < q * q + 2 * a * q + (a * a + b * b) ∧
      0 < q * q - 2 * a * q + (a * a + b * b)) ↔
    a * a + b * b < q * q := by
  constructor
  · intro hm
    exact ax_pos_sub_iff.mp hm.1
  · intro hd
    refine ⟨ax_pos_sub_iff.mpr hd, ?_, ?_⟩
    · rw [← schur_curl_scaled_m2_identity]
      by_cases hqa : q + a = 0
      · have hqeq : a = -q := by
          have hh := ax_neg_eq_of_add_eq_zero hqa
          exact hh.symm
        have hb : b ≠ 0 := by
          intro hb0
          rw [hb0, Int.mul_zero, Int.add_zero, hqeq, ax_neg_mul_neg] at hd
          exact ax_not_lt_of_ge (ax_le_refl (q * q)) hd
        exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg (q + a)) (ax_sq_pos_of_ne_zero hb)
      · exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hqa) (ax_sq_nonneg b)
    · rw [← schur_curl_scaled_m3_identity]
      by_cases hqa : q - a = 0
      · have hqeq : q = a := ax_eq_of_sub_eq_zero hqa
        have hb : b ≠ 0 := by
          intro hb0
          rw [hb0, Int.mul_zero, Int.add_zero, hqeq] at hd
          exact ax_not_lt_of_ge (ax_le_refl (a * a)) hd
        exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg (q - a)) (ax_sq_pos_of_ne_zero hb)
      · exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hqa) (ax_sq_nonneg b)

theorem schur_scaled_boundary_not_stable {q t d : Int} (hd : q ≤ d)
    (hm : 0 < q - d ∧ 0 < q + t + d ∧ 0 < q - t + d) : False :=
  ax_not_lt_of_ge hd (ax_pos_sub_iff.mp hm.1)

/-! ### Non-normal shear `A(a, q, s)` and `A_s = [[1/2, s], [0, 1/2]]` Lyapunov theorems -/

theorem shear_general_schur_stable (a q s : Int) (ha : a * a < q * q) :
    0 < q * q - (Mat2.shearScaled a s).det ∧
      0 < q * q + q * (Mat2.shearScaled a s).trace + (Mat2.shearScaled a s).det ∧
      0 < q * q - q * (Mat2.shearScaled a s).trace + (Mat2.shearScaled a s).det := by
  have htr : (Mat2.shearScaled a s).trace = 2 * a := (ax_two_mul a).symm
  have hdt : (Mat2.shearScaled a s).det = a * a := by
    show a * a - s * 0 = a * a
    rw [Int.mul_zero, ax_sub_zero]
  rw [htr, hdt]
  have h1 : 0 < q * q - a * a := ax_pos_sub_iff.mpr ha
  have h2 : q * q + q * (2 * a) + a * a = (q + a) * (q + a) := by
    let env := envAt [q, a]
    exact pexpr_eq env
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0))
          (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.const 2) (PExpr.var 1))))
        (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 0) (PExpr.var 1)))
      rfl
  have h3 : q * q - q * (2 * a) + a * a = (q - a) * (q - a) := by
    let env := envAt [q, a]
    exact pexpr_eq env
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0))
          (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.const 2) (PExpr.var 1))))
        (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
      rfl
  have hne1 : q + a ≠ 0 := by
    intro h0
    have hqeq : a = -q := (ax_neg_eq_of_add_eq_zero h0).symm
    rw [hqeq, ax_neg_mul_neg] at ha
    exact ax_not_lt_of_ge (ax_le_refl (q * q)) ha
  have hne2 : q - a ≠ 0 := by
    intro h0
    have hqeq : q = a := ax_eq_of_sub_eq_zero h0
    rw [hqeq] at ha
    exact ax_not_lt_of_ge (ax_le_refl (a * a)) ha
  rw [h2, h3]
  exact ⟨h1, ax_sq_pos_of_ne_zero hne1, ax_sq_pos_of_ne_zero hne2⟩

theorem shear_general_lyapunov_det (a q s M : Int) :
    (q * q - a * a) * (M * (q * q - a * a) - s * s) - (-a * s) * (-a * s) =
      M * (q * q - a * a) * (q * q - a * a) - q * q * (s * s) := by
  let env := envAt [a, q, s, M]
  let rho := PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 0))
  exact pexpr_eq env
    (PExpr.sub
      (PExpr.mul rho (PExpr.sub (PExpr.mul (PExpr.var 3) rho) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
      (PExpr.mul (PExpr.mul (PExpr.neg (PExpr.var 0)) (PExpr.var 2))
        (PExpr.mul (PExpr.neg (PExpr.var 0)) (PExpr.var 2))))
    (PExpr.sub
      (PExpr.mul (PExpr.mul (PExpr.var 3) rho) rho)
      (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    rfl

theorem shear_general_lyapunov_sos (a q s M x y : Int) :
    (q * q - a * a) * (q * q * (x * x + M * (y * y)) -
        ((a * x + s * y) * (a * x + s * y) + M * (a * y) * (a * y))) =
      ((q * q - a * a) * x - a * s * y) * ((q * q - a * a) * x - a * s * y) +
        (M * (q * q - a * a) * (q * q - a * a) - q * q * (s * s)) * (y * y) := by
  have hsq : (a * x + s * y) * (a * x + s * y) =
      a * a * (x * x) + 2 * (a * s) * x * y + s * s * (y * y) := by
    let env := envAt [a, s, x, y]
    let vA := PExpr.var 0; let vS := PExpr.var 1; let vX := PExpr.var 2; let vY := PExpr.var 3
    let axsy := PExpr.add (PExpr.mul vA vX) (PExpr.mul vS vY)
    exact pexpr_eq env (PExpr.mul axsy axsy)
      (PExpr.add (PExpr.add
        (PExpr.mul (PExpr.mul vA vA) (PExpr.mul vX vX))
        (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.mul vA vS)) vX) vY))
        (PExpr.mul (PExpr.mul vS vS) (PExpr.mul vY vY))) rfl
  have hmay : M * (a * y) * (a * y) = M * (a * a) * (y * y) := by
    let env := envAt [M, a, y]
    let vM := PExpr.var 0; let vA := PExpr.var 1; let vY := PExpr.var 2
    exact pexpr_eq env (PExpr.mul (PExpr.mul vM (PExpr.mul vA vY)) (PExpr.mul vA vY))
      (PExpr.mul (PExpr.mul vM (PExpr.mul vA vA)) (PExpr.mul vY vY)) rfl
  have hform : q * q * (x * x + M * (y * y)) -
        ((a * x + s * y) * (a * x + s * y) + M * (a * y) * (a * y)) =
      (q * q - a * a) * (x * x) + 2 * (-a * s) * x * y +
        (M * (q * q - a * a) - s * s) * (y * y) := by
    rw [hsq, hmay]
    let env := envAt [q * q, a * a, s * s, a * s, M, x * x, x * y, y * y]
    let vQ2 := PExpr.var 0; let vA2 := PExpr.var 1; let vS2 := PExpr.var 2; let vAS := PExpr.var 3
    let vM := PExpr.var 4; let vXX := PExpr.var 5; let vXY := PExpr.var 6; let vYY := PExpr.var 7
    have hxy1 : 2 * (a * s) * x * y = 2 * (a * s) * (x * y) := ax_mul_assoc _ x y
    have hxy2 : 2 * (-a * s) * x * y = 2 * (-(a * s)) * (x * y) := by
      rw [ax_neg_mul, ax_mul_assoc]
    rw [hxy1, hxy2]
    exact pexpr_eq env
      (PExpr.sub (PExpr.mul vQ2 (PExpr.add vXX (PExpr.mul vM vYY)))
        (PExpr.add (PExpr.add (PExpr.add (PExpr.mul vA2 vXX)
          (PExpr.mul (PExpr.mul (PExpr.const 2) vAS) vXY))
          (PExpr.mul vS2 vYY)) (PExpr.mul (PExpr.mul vM vA2) vYY)))
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.sub vQ2 vA2) vXX)
        (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.neg vAS)) vXY))
        (PExpr.mul (PExpr.sub (PExpr.mul vM (PExpr.sub vQ2 vA2)) vS2) vYY)) rfl
  rw [hform, ← ax_sylvester2_sos, shear_general_lyapunov_det]
  have hlin : (q * q - a * a) * x + (-a * s) * y = (q * q - a * a) * x - a * s * y := by
    rw [ax_neg_mul, ax_neg_mul, ← Int.sub_eq_add_neg]
  rw [hlin]

theorem shear_general_lyapunov_decay {a q s M x y : Int}
    (ha : a * a < q * q)
    (hM : q * q * (s * s) < M * (q * q - a * a) * (q * q - a * a))
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (a * x + s * y) * (a * x + s * y) + M * (a * y) * (a * y) <
      q * q * (x * x + M * (y * y)) := by
  have hrho : 0 < q * q - a * a := ax_pos_sub_iff.mpr ha
  have hdet : 0 < M * (q * q - a * a) * (q * q - a * a) - q * q * (s * s) :=
    ax_pos_sub_iff.mpr hM
  apply ax_pos_sub_iff.mp
  apply ax_pos_of_mul_pos_left hrho
  rw [shear_general_lyapunov_sos]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      cases hxy with
      | inl hx => exact hx
      | inr hy0 => exact (hy0 hy).elim
    have hlin : (q * q - a * a) * x - a * s * y ≠ 0 := by
      rw [hy, Int.mul_zero, ax_sub_zero]
      intro h0
      cases ax_mul_eq_zero h0 with
      | inl hr0 => rw [hr0] at hrho; exact ax_not_lt_of_ge (ax_le_refl 0) hrho
      | inr hx0 => exact hx hx0
    exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hlin)
      (ax_mul_nonneg (ax_nonneg_of_pos hdet) (ax_sq_nonneg y))
  · exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg _)
      (ax_mul_pos hdet (ax_sq_pos_of_ne_zero hy))

theorem shear_half_lyapunov_det (s M : Int) :
    3 * (3 * M - 4 * s * s) - (-2 * s) * (-2 * s) = 9 * M - 16 * s * s := by
  let env := envAt [s, M]
  let vS := PExpr.var 0; let vM := PExpr.var 1
  exact pexpr_eq env
    (PExpr.sub
      (PExpr.mul (PExpr.const 3)
        (PExpr.sub (PExpr.mul (PExpr.const 3) vM)
          (PExpr.mul (PExpr.mul (PExpr.const 4) vS) vS)))
      (PExpr.mul (PExpr.mul (PExpr.const (-2)) vS) (PExpr.mul (PExpr.const (-2)) vS)))
    (PExpr.sub (PExpr.mul (PExpr.const 9) vM) (PExpr.mul (PExpr.mul (PExpr.const 16) vS) vS))
    rfl

theorem shear_half_lyapunov_form_eq (s M x y : Int) :
    4 * (x * x + M * (y * y)) - ((x + 2 * s * y) * (x + 2 * s * y) + M * (y * y)) =
      3 * (x * x) - 4 * s * x * y + (3 * M - 4 * s * s) * (y * y) := by
  let env := envAt [s, M, x, y]
  let vS := PExpr.var 0; let vM := PExpr.var 1; let vX := PExpr.var 2; let vY := PExpr.var 3
  let x2sy := PExpr.add vX (PExpr.mul (PExpr.mul (PExpr.const 2) vS) vY)
  exact pexpr_eq env
    (PExpr.sub
      (PExpr.mul (PExpr.const 4) (PExpr.add (PExpr.mul vX vX) (PExpr.mul vM (PExpr.mul vY vY))))
      (PExpr.add (PExpr.mul x2sy x2sy) (PExpr.mul vM (PExpr.mul vY vY))))
    (PExpr.add
      (PExpr.sub (PExpr.mul (PExpr.const 3) (PExpr.mul vX vX))
        (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 4) vS) vX) vY))
      (PExpr.mul
        (PExpr.sub (PExpr.mul (PExpr.const 3) vM) (PExpr.mul (PExpr.mul (PExpr.const 4) vS) vS))
        (PExpr.mul vY vY)))
    rfl

theorem shear_half_lyapunov_sos (s M x y : Int) :
    3 * (4 * (x * x + M * (y * y)) - ((x + 2 * s * y) * (x + 2 * s * y) + M * (y * y))) =
      (3 * x - 2 * s * y) * (3 * x - 2 * s * y) + (9 * M - 16 * s * s) * (y * y) := by
  rw [shear_half_lyapunov_form_eq, ← ax_shear_sos]

theorem shear_half_lyapunov_decay {s M x y : Int} (hM : 16 * s * s < 9 * M)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (x + 2 * s * y) * (x + 2 * s * y) + M * (y * y) < 4 * (x * x + M * (y * y)) := by
  have hdet : 0 < 9 * M - 16 * s * s := ax_pos_sub_iff.mpr hM
  apply ax_pos_sub_iff.mp
  apply ax_pos_of_mul_pos_left ax_pos_three
  rw [shear_half_lyapunov_sos]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      cases hxy with
      | inl hx => exact hx
      | inr hy0 => exact (hy0 hy).elim
    have hlin : 3 * x - 2 * s * y ≠ 0 := by
      rw [hy, Int.mul_zero, ax_sub_zero]
      intro h0
      cases ax_mul_eq_zero h0 with
      | inl h3 => cases h3
      | inr hx0 => exact hx hx0
    exact ax_add_pos_of_pos_of_nonneg (ax_sq_pos_of_ne_zero hlin)
      (ax_mul_nonneg (ax_nonneg_of_pos hdet) (ax_sq_nonneg y))
  · exact ax_add_pos_of_nonneg_of_pos (ax_sq_nonneg _)
      (ax_mul_pos hdet (ax_sq_pos_of_ne_zero hy))

theorem shear_half_threshold_sharp {s M : Int} (hM : 9 * M ≤ 16 * s * s) :
    4 * ((2 * s) * (2 * s) + M * (3 * 3)) ≤
      (2 * s + 2 * s * 3) * (2 * s + 2 * s * 3) + M * (3 * 3) := by
  have h1 : 3 * (4 * ((2 * s) * (2 * s) + M * (3 * 3)) -
      ((2 * s + 2 * s * 3) * (2 * s + 2 * s * 3) + M * (3 * 3))) =
      9 * (9 * M - 16 * s * s) := by
    let env := envAt [s, M]
    let vS := PExpr.var 0; let vM := PExpr.var 1
    let x := PExpr.mul (PExpr.const 2) vS
    let y := PExpr.const 3
    let x2sy := PExpr.add x (PExpr.mul (PExpr.mul (PExpr.const 2) vS) y)
    exact pexpr_eq env
      (PExpr.mul (PExpr.const 3)
        (PExpr.sub
          (PExpr.mul (PExpr.const 4) (PExpr.add (PExpr.mul x x) (PExpr.mul vM (PExpr.mul y y))))
          (PExpr.add (PExpr.mul x2sy x2sy) (PExpr.mul vM (PExpr.mul y y)))))
      (PExpr.mul (PExpr.const 9)
        (PExpr.sub (PExpr.mul (PExpr.const 9) vM) (PExpr.mul (PExpr.mul (PExpr.const 16) vS) vS)))
      rfl
  have hnp : 9 * M - 16 * s * s ≤ 0 := by
    show Int.NonNeg (0 - (9 * M - 16 * s * s))
    rw [ax_zero_sub, ax_neg_sub]
    exact ax_le_def.mp hM
  have hprod : 3 * (4 * ((2 * s) * (2 * s) + M * (3 * 3)) -
      ((2 * s + 2 * s * 3) * (2 * s + 2 * s * 3) + M * (3 * 3))) ≤ 0 := by
    rw [h1]
    exact ax_mul_nonpos_of_nonpos_right ax_pos_nine hnp
  have hdiff_nn : 0 ≤ ((2 * s + 2 * s * 3) * (2 * s + 2 * s * 3) + M * (3 * 3)) -
      4 * ((2 * s) * (2 * s) + M * (3 * 3)) := by
    apply ax_nonneg_of_mul_nonneg_left ax_pos_three
    have hneg : 0 ≤ -(3 * (4 * ((2 * s) * (2 * s) + M * (3 * 3)) -
        ((2 * s + 2 * s * 3) * (2 * s + 2 * s * 3) + M * (3 * 3)))) := by
      have hh : Int.NonNeg (0 - 3 * (4 * ((2 * s) * (2 * s) + M * (3 * 3)) -
          ((2 * s + 2 * s * 3) * (2 * s + 2 * s * 3) + M * (3 * 3)))) := ax_le_def.mp hprod
      rw [ax_zero_sub] at hh
      show Int.NonNeg (-(3 * _) - 0)
      rw [ax_sub_zero]
      exact hh
    rw [ax_mul_neg_eq, ax_neg_sub] at hneg
    exact hneg
  exact ax_sub_nonneg_iff.mp hdiff_nn

theorem shear_half_identity_metric_indefinite {s : Int} (hs : s ≠ 0) :
    9 * 1 - 16 * s * s < 0 := by
  have hs2 : 1 ≤ s * s := by
    have hp : 0 < s * s := ax_sq_pos_of_ne_zero hs
    obtain ⟨n, hn⟩ := ax_exists_succ_of_pos hp
    rw [hn]
    show Int.NonNeg (((n + 1 : Nat) : Int) - 1)
    rw [Int.natCast_add_one, ax_add_sub_one_cancel]
    exact Int.NonNeg.mk n
  have h16 : 16 ≤ 16 * (s * s) := by
    have hm := ax_mul_le_mul_of_nonneg_left (ax_ofNat_nonneg 16) hs2
    rwa [ax_mul_one] at hm
  have h9lt : 9 < 16 * (s * s) := ax_lt_of_le_of_lt (Int.NonNeg.mk 6) (by
    show Int.NonNeg (16 * (s * s) - (15 + 1))
    exact ax_le_def.mp h16)
  have hid : 9 * 1 - 16 * s * s = -(16 * (s * s) - 9) := by
    let env := envAt [s]
    exact pexpr_eq env
      (PExpr.sub (PExpr.mul (PExpr.const 9) (PExpr.const 1))
        (PExpr.mul (PExpr.mul (PExpr.const 16) (PExpr.var 0)) (PExpr.var 0)))
      (PExpr.neg (PExpr.sub (PExpr.mul (PExpr.const 16) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
        (PExpr.const 9)))
      rfl
  rw [hid]
  exact ax_neg_pos (ax_pos_sub_iff.mpr h9lt)

theorem shear_half_transient_spike_e2 {s : Int} (hs : s ≠ 0) :
    4 < 1 + 4 * (s * s) := by
  have hs2 : 1 ≤ s * s := by
    have hp : 0 < s * s := ax_sq_pos_of_ne_zero hs
    obtain ⟨n, hn⟩ := ax_exists_succ_of_pos hp
    rw [hn]
    show Int.NonNeg (((n + 1 : Nat) : Int) - 1)
    rw [Int.natCast_add_one, ax_add_sub_one_cancel]
    exact Int.NonNeg.mk n
  have h4 : 4 ≤ 4 * (s * s) := by
    have hm := ax_mul_le_mul_of_nonneg_left (ax_ofNat_nonneg 4) hs2
    rwa [ax_mul_one] at hm
  have hadd : 4 + 1 ≤ 4 * (s * s) + 1 := ax_add_le_add_right h4 1
  rw [ax_add_comm (4 * (s * s)) 1] at hadd
  exact hadd

/-! ### Cleared-denominator `3x3` Sylvester criterion & `3x3` coupled curl-shear Lyapunov certification -/

def quad3 (a b d c e f x y z : Int) : Int :=
  a * (x * x) + c * (y * y) + f * (z * z) + 2 * b * x * y + 2 * d * x * z + 2 * e * y * z

def det3 (a b d c e f : Int) : Int :=
  a * (c * f - e * e) - b * (b * f - d * e) + d * (b * e - c * d)

theorem sylvester3_schur_identity (a b d c e f : Int) :
    (a * c - b * b) * (a * f - d * d) - (a * e - b * d) * (a * e - b * d) =
      a * det3 a b d c e f := by
  let env := envAt [a, b, d, c, e, f]
  let vA := PExpr.var 0; let vB := PExpr.var 1; let vD := PExpr.var 2
  let vC := PExpr.var 3; let vE := PExpr.var 4; let vF := PExpr.var 5
  let d2 := PExpr.sub (PExpr.mul vA vC) (PExpr.mul vB vB)
  let afd := PExpr.sub (PExpr.mul vA vF) (PExpr.mul vD vD)
  let aebd := PExpr.sub (PExpr.mul vA vE) (PExpr.mul vB vD)
  let d3 := PExpr.add
    (PExpr.sub (PExpr.mul vA (PExpr.sub (PExpr.mul vC vF) (PExpr.mul vE vE)))
      (PExpr.mul vB (PExpr.sub (PExpr.mul vB vF) (PExpr.mul vD vE))))
    (PExpr.mul vD (PExpr.sub (PExpr.mul vB vE) (PExpr.mul vC vD)))
  exact pexpr_eq env
    (PExpr.sub (PExpr.mul d2 afd) (PExpr.mul aebd aebd))
    (PExpr.mul vA d3)
    rfl

theorem sylvester3_sos_identity (a b d c e f x y z : Int) :
    a * (a * c - b * b) * quad3 a b d c e f x y z =
      (a * c - b * b) * ((a * x + b * y + d * z) * (a * x + b * y + d * z)) +
        ((a * c - b * b) * y + (a * e - b * d) * z) * ((a * c - b * b) * y + (a * e - b * d) * z) +
        a * det3 a b d c e f * (z * z) := by
  have hqsplit : quad3 a b d c e f x y z =
      a * (x * x) + 2 * (b * y + d * z) * x +
        (c * (y * y) + 2 * e * y * z + f * (z * z)) := by
    show a * (x * x) + c * (y * y) + f * (z * z) + 2 * b * x * y + 2 * d * x * z + 2 * e * y * z =
      a * (x * x) + 2 * (b * y + d * z) * x + (c * (y * y) + 2 * e * y * z + f * (z * z))
    have hbd : 2 * b * x * y + 2 * d * x * z = 2 * (b * y + d * z) * x := by
      let env := envAt [b, d, x, y, z]
      let vB := PExpr.var 0; let vD := PExpr.var 1; let vX := PExpr.var 2
      let vY := PExpr.var 3; let vZ := PExpr.var 4
      exact pexpr_eq env
        (PExpr.add
          (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) vB) vX) vY)
          (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) vD) vX) vZ))
        (PExpr.mul (PExpr.mul (PExpr.const 2)
          (PExpr.add (PExpr.mul vB vY) (PExpr.mul vD vZ))) vX) rfl
    let env := envAt [a * (x * x), c * (y * y), f * (z * z), 2 * b * x * y, 2 * d * x * z, 2 * e * y * z]
    have hrearr : a * (x * x) + c * (y * y) + f * (z * z) + 2 * b * x * y + 2 * d * x * z + 2 * e * y * z =
        a * (x * x) + (2 * b * x * y + 2 * d * x * z) + (c * (y * y) + 2 * e * y * z + f * (z * z)) :=
      pexpr_eq env
        (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
          (PExpr.var 3)) (PExpr.var 4)) (PExpr.var 5))
        (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.add (PExpr.var 3) (PExpr.var 4)))
          (PExpr.add (PExpr.add (PExpr.var 1) (PExpr.var 5)) (PExpr.var 2))) rfl
    rw [hrearr, hbd]
  have hstep1 : a * quad3 a b d c e f x y z =
      (a * x + b * y + d * z) * (a * x + b * y + d * z) +
        (a * (c * (y * y) + 2 * e * y * z + f * (z * z)) - (b * y + d * z) * (b * y + d * z)) := by
    rw [hqsplit]
    have hcomp : a * (a * (x * x) + 2 * (b * y + d * z) * x + (c * (y * y) + 2 * e * y * z + f * (z * z))) =
        (a * x + (b * y + d * z)) * (a * x + (b * y + d * z)) +
          (a * (c * (y * y) + 2 * e * y * z + f * (z * z)) - (b * y + d * z) * (b * y + d * z)) := by
      let env := envAt [a, x, b * y + d * z, c * (y * y) + 2 * e * y * z + f * (z * z)]
      let vA := PExpr.var 0; let vX := PExpr.var 1; let vU := PExpr.var 2; let vW := PExpr.var 3
      let axu := PExpr.add (PExpr.mul vA vX) vU
      exact pexpr_eq env
        (PExpr.mul vA (PExpr.add (PExpr.add (PExpr.mul vA (PExpr.mul vX vX))
          (PExpr.mul (PExpr.mul (PExpr.const 2) vU) vX)) vW))
        (PExpr.add (PExpr.mul axu axu) (PExpr.sub (PExpr.mul vA vW) (PExpr.mul vU vU))) rfl
    rw [hcomp, ← ax_add_assoc (a * x) (b * y) (d * z)]
  have hstep2 : a * (c * (y * y) + 2 * e * y * z + f * (z * z)) - (b * y + d * z) * (b * y + d * z) =
      (a * c - b * b) * (y * y) + 2 * (a * e - b * d) * y * z + (a * f - d * d) * (z * z) := by
    have hsq : (b * y + d * z) * (b * y + d * z) =
        b * b * (y * y) + 2 * (b * d) * (y * z) + d * d * (z * z) := by
      let env := envAt [b, d, y, z]
      let vB := PExpr.var 0; let vD := PExpr.var 1; let vY := PExpr.var 2; let vZ := PExpr.var 3
      let bydz := PExpr.add (PExpr.mul vB vY) (PExpr.mul vD vZ)
      exact pexpr_eq env (PExpr.mul bydz bydz)
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul vB vB) (PExpr.mul vY vY))
          (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.mul vB vD)) (PExpr.mul vY vZ)))
          (PExpr.mul (PExpr.mul vD vD) (PExpr.mul vZ vZ))) rfl
    have hyz1 : 2 * e * y * z = 2 * e * (y * z) := ax_mul_assoc (2 * e) y z
    have hyz2 : 2 * (a * e - b * d) * y * z = 2 * (a * e - b * d) * (y * z) :=
      ax_mul_assoc (2 * (a * e - b * d)) y z
    rw [hsq, hyz1, hyz2]
    let env := envAt [a, c, e, f, b * b, b * d, d * d, y * y, y * z, z * z]
    let vA := PExpr.var 0; let vC := PExpr.var 1; let vE := PExpr.var 2; let vF := PExpr.var 3
    let vBB := PExpr.var 4; let vBD := PExpr.var 5; let vDD := PExpr.var 6
    let vYY := PExpr.var 7; let vYZ := PExpr.var 8; let vZZ := PExpr.var 9
    exact pexpr_eq env
      (PExpr.sub
        (PExpr.mul vA (PExpr.add (PExpr.add (PExpr.mul vC vYY)
          (PExpr.mul (PExpr.mul (PExpr.const 2) vE) vYZ)) (PExpr.mul vF vZZ)))
        (PExpr.add (PExpr.add (PExpr.mul vBB vYY)
          (PExpr.mul (PExpr.mul (PExpr.const 2) vBD) vYZ)) (PExpr.mul vDD vZZ)))
      (PExpr.add (PExpr.add
        (PExpr.mul (PExpr.sub (PExpr.mul vA vC) vBB) vYY)
        (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.mul vA vE) vBD)) vYZ))
        (PExpr.mul (PExpr.sub (PExpr.mul vA vF) vDD) vZZ)) rfl
  rw [ax_mul_comm a (a * c - b * b), ax_mul_assoc, hstep1, hstep2, ax_mul_add,
    ← ax_sylvester2_sos, sylvester3_schur_identity, ← ax_add_assoc]

theorem sylvester3_pos {a b d c e f x y z : Int}
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) (hd3 : 0 < det3 a b d c e f)
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < quad3 a b d c e f x y z := by
  have had2 : 0 < a * (a * c - b * b) := ax_mul_pos ha hd2
  apply ax_pos_of_mul_pos_left had2
  rw [sylvester3_sos_identity]
  have ht1_nn : 0 ≤ (a * c - b * b) * ((a * x + b * y + d * z) * (a * x + b * y + d * z)) :=
    ax_mul_nonneg (ax_nonneg_of_pos hd2) (ax_sq_nonneg _)
  have ht2_nn : 0 ≤ ((a * c - b * b) * y + (a * e - b * d) * z) *
      ((a * c - b * b) * y + (a * e - b * d) * z) := ax_sq_nonneg _
  have ht3_nn : 0 ≤ a * det3 a b d c e f * (z * z) :=
    ax_mul_nonneg (ax_nonneg_of_pos (ax_mul_pos ha hd3)) (ax_sq_nonneg z)
  by_cases hz : z = 0
  · by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        cases hxyz with
        | inl hx => exact hx
        | inr hyz =>
            cases hyz with
            | inl hy0 => exact (hy0 hy).elim
            | inr hz0 => exact (hz0 hz).elim
      have hax : a * x + b * y + d * z ≠ 0 := by
        rw [hy, hz, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]
        intro h0
        cases ax_mul_eq_zero h0 with
        | inl ha0 => rw [ha0] at ha; exact ax_not_lt_of_ge (ax_le_refl 0) ha
        | inr hx0 => exact hx hx0
      have ht1 : 0 < (a * c - b * b) * ((a * x + b * y + d * z) * (a * x + b * y + d * z)) :=
        ax_mul_pos hd2 (ax_sq_pos_of_ne_zero hax)
      exact ax_add_pos_of_pos_of_nonneg (ax_add_pos_of_pos_of_nonneg ht1 ht2_nn) ht3_nn
    · have hlin2 : (a * c - b * b) * y + (a * e - b * d) * z ≠ 0 := by
        rw [hz, Int.mul_zero, Int.add_zero]
        intro h0
        cases ax_mul_eq_zero h0 with
        | inl hd0 => rw [hd0] at hd2; exact ax_not_lt_of_ge (ax_le_refl 0) hd2
        | inr hy0 => exact hy hy0
      have ht2 : 0 < ((a * c - b * b) * y + (a * e - b * d) * z) *
          ((a * c - b * b) * y + (a * e - b * d) * z) := ax_sq_pos_of_ne_zero hlin2
      exact ax_add_pos_of_pos_of_nonneg (ax_add_pos_of_nonneg_of_pos ht1_nn ht2) ht3_nn
  · have ht3 : 0 < a * det3 a b d c e f * (z * z) :=
      ax_mul_pos (ax_mul_pos ha hd3) (ax_sq_pos_of_ne_zero hz)
    exact ax_add_pos_of_nonneg_of_pos (ax_add_nonneg ht1_nn ht2_nn) ht3

theorem sylvester3_nonneg {a b d c e f x y z : Int}
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) (hd3 : 0 ≤ det3 a b d c e f) :
    0 ≤ quad3 a b d c e f x y z := by
  apply ax_nonneg_of_mul_nonneg_left (ax_mul_pos ha hd2)
  rw [sylvester3_sos_identity]
  exact ax_add_nonneg
    (ax_add_nonneg
      (ax_mul_nonneg (ax_nonneg_of_pos hd2) (ax_sq_nonneg _))
      (ax_sq_nonneg _))
    (ax_mul_nonneg (ax_mul_nonneg (ax_nonneg_of_pos ha) hd3) (ax_sq_nonneg z))

theorem sylvester3_neg_witness_identity (a b d c e f : Int) :
    a * (a * c - b * b) *
        quad3 a b d c e f (b * (a * e - b * d) - d * (a * c - b * b))
          (-a * (a * e - b * d)) (a * (a * c - b * b)) =
      a * det3 a b d c e f * ((a * (a * c - b * b)) * (a * (a * c - b * b))) := by
  let x := b * (a * e - b * d) - d * (a * c - b * b)
  let y := -a * (a * e - b * d)
  let z := a * (a * c - b * b)
  rw [sylvester3_sos_identity a b d c e f x y z]
  have hlin1 : a * x + b * y + d * z = 0 := by
    let env := envAt [a, b, d, a * c - b * b, a * e - b * d]
    let vA := PExpr.var 0; let vB := PExpr.var 1; let vD := PExpr.var 2
    let vD2 := PExpr.var 3; let vAE := PExpr.var 4
    let ex := PExpr.sub (PExpr.mul vB vAE) (PExpr.mul vD vD2)
    let ey := PExpr.mul (PExpr.neg vA) vAE
    let ez := PExpr.mul vA vD2
    exact pexpr_eq env
      (PExpr.add (PExpr.add (PExpr.mul vA ex) (PExpr.mul vB ey)) (PExpr.mul vD ez))
      (PExpr.const 0)
      rfl
  have hlin2 : (a * c - b * b) * y + (a * e - b * d) * z = 0 := by
    let env := envAt [a, a * c - b * b, a * e - b * d]
    let vA := PExpr.var 0; let vD2 := PExpr.var 1; let vAE := PExpr.var 2
    exact pexpr_eq env
      (PExpr.add (PExpr.mul vD2 (PExpr.mul (PExpr.neg vA) vAE))
        (PExpr.mul vAE (PExpr.mul vA vD2)))
      (PExpr.const 0)
      rfl
  rw [hlin1, hlin2, Int.mul_zero, Int.mul_zero, ax_zero_add, ax_zero_add]

theorem sylvester3_neg_witness {a b d c e f : Int}
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) (hd3 : det3 a b d c e f < 0) :
    quad3 a b d c e f (b * (a * e - b * d) - d * (a * c - b * b))
      (-a * (a * e - b * d)) (a * (a * c - b * b)) < 0 := by
  have had2 : 0 < a * (a * c - b * b) := ax_mul_pos ha hd2
  have hne : a * (a * c - b * b) ≠ 0 := fun h0 => by
    rw [h0] at had2; exact ax_not_lt_of_ge (ax_le_refl 0) had2
  have hsq : 0 < (a * (a * c - b * b)) * (a * (a * c - b * b)) := ax_sq_pos_of_ne_zero hne
  have hneg : a * det3 a b d c e f * ((a * (a * c - b * b)) * (a * (a * c - b * b))) < 0 := by
    have h1 : a * det3 a b d c e f < 0 := ax_mul_neg_of_pos_of_neg ha hd3
    have h2 : 0 < -(a * det3 a b d c e f) * ((a * (a * c - b * b)) * (a * (a * c - b * b))) :=
      ax_mul_pos (ax_pos_neg_of_neg_lt h1) hsq
    rw [ax_neg_mul] at h2
    exact ax_neg_lt_of_pos_neg h2
  rw [← sylvester3_neg_witness_identity] at hneg
  have hpos : 0 < a * (a * c - b * b) *
      (-quad3 a b d c e f (b * (a * e - b * d) - d * (a * c - b * b))
        (-a * (a * e - b * d)) (a * (a * c - b * b))) := by
    rw [ax_mul_neg]
    exact ax_pos_neg_of_neg_lt hneg
  exact ax_neg_lt_of_pos_neg (ax_pos_of_mul_pos_left had2 hpos)

theorem sylvester3_pd_iff {a b d c e f : Int}
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) :
    (∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < quad3 a b d c e f x y z) ↔
      0 < det3 a b d c e f := by
  constructor
  · intro hpd
    have had2 : 0 < a * (a * c - b * b) := ax_mul_pos ha hd2
    have hne : a * (a * c - b * b) ≠ 0 := fun h0 => by
      rw [h0] at had2; exact ax_not_lt_of_ge (ax_le_refl 0) had2
    have hq := hpd (b * (a * e - b * d) - d * (a * c - b * b))
      (-a * (a * e - b * d)) (a * (a * c - b * b)) (Or.inr (Or.inr hne))
    have hmul : 0 < a * (a * c - b * b) *
        quad3 a b d c e f (b * (a * e - b * d) - d * (a * c - b * b))
          (-a * (a * e - b * d)) (a * (a * c - b * b)) := ax_mul_pos had2 hq
    rw [sylvester3_neg_witness_identity] at hmul
    have hsq : 0 < (a * (a * c - b * b)) * (a * (a * c - b * b)) := ax_sq_pos_of_ne_zero hne
    rw [ax_mul_comm (a * det3 a b d c e f)] at hmul
    exact ax_pos_of_mul_pos_left ha (ax_pos_of_mul_pos_left hsq hmul)
  · intro hd3 x y z hxyz
    exact sylvester3_pos ha hd2 hd3 hxyz

/-! ### `3x3` coupled curl-shear Lyapunov certification over all `Int` -/

theorem curl_shear3_lyapunov_form_eq (q a b c1 c2 r M x y z : Int) :
    q * q * (x * x + y * y + M * (z * z)) -
        ((a * x - b * y + c1 * z) * (a * x - b * y + c1 * z) +
         (b * x + a * y + c2 * z) * (b * x + a * y + c2 * z) +
         M * (r * z) * (r * z)) =
      quad3 (q * q - (a * a + b * b)) 0 (-(a * c1 + b * c2))
        (q * q - (a * a + b * b)) (b * c1 - a * c2)
        (M * (q * q - r * r) - (c1 * c1 + c2 * c2)) x y z := by
  have hsq : (a * x - b * y + c1 * z) * (a * x - b * y + c1 * z) +
      (b * x + a * y + c2 * z) * (b * x + a * y + c2 * z) =
      ((a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y)) +
        2 * (c1 * (a * x - b * y) + c2 * (b * x + a * y)) * z +
        (c1 * c1 + c2 * c2) * (z * z) := by
    let env := envAt [a * x - b * y, b * x + a * y, c1, c2, z]
    let vU := PExpr.var 0; let vV := PExpr.var 1; let vC1 := PExpr.var 2
    let vC2 := PExpr.var 3; let vZ := PExpr.var 4
    let uc1 := PExpr.add vU (PExpr.mul vC1 vZ)
    let vc2 := PExpr.add vV (PExpr.mul vC2 vZ)
    exact pexpr_eq env
      (PExpr.add (PExpr.mul uc1 uc1) (PExpr.mul vc2 vc2))
      (PExpr.add (PExpr.add
        (PExpr.add (PExpr.mul vU vU) (PExpr.mul vV vV))
        (PExpr.mul (PExpr.mul (PExpr.const 2)
          (PExpr.add (PExpr.mul vC1 vU) (PExpr.mul vC2 vV))) vZ))
        (PExpr.mul (PExpr.add (PExpr.mul vC1 vC1) (PExpr.mul vC2 vC2)) (PExpr.mul vZ vZ))) rfl
  have hcross : c1 * (a * x - b * y) + c2 * (b * x + a * y) =
      (a * c1 + b * c2) * x - (b * c1 - a * c2) * y := by
    let env := envAt [a, b, c1, c2, x, y]
    let vA := PExpr.var 0; let vB := PExpr.var 1; let vC1 := PExpr.var 2
    let vC2 := PExpr.var 3; let vX := PExpr.var 4; let vY := PExpr.var 5
    exact pexpr_eq env
      (PExpr.add (PExpr.mul vC1 (PExpr.sub (PExpr.mul vA vX) (PExpr.mul vB vY)))
        (PExpr.mul vC2 (PExpr.add (PExpr.mul vB vX) (PExpr.mul vA vY))))
      (PExpr.sub (PExpr.mul (PExpr.add (PExpr.mul vA vC1) (PExpr.mul vB vC2)) vX)
        (PExpr.mul (PExpr.sub (PExpr.mul vB vC1) (PExpr.mul vA vC2)) vY)) rfl
  have hrz : M * (r * z) * (r * z) = M * (r * r) * (z * z) := by
    let env := envAt [M, r, z]
    let vM := PExpr.var 0; let vR := PExpr.var 1; let vZ := PExpr.var 2
    exact pexpr_eq env (PExpr.mul (PExpr.mul vM (PExpr.mul vR vZ)) (PExpr.mul vR vZ))
      (PExpr.mul (PExpr.mul vM (PExpr.mul vR vR)) (PExpr.mul vZ vZ)) rfl
  rw [hsq, curl_energy_identity, hcross, hrz]
  show q * q * (x * x + y * y + M * (z * z)) -
      ((a * a + b * b) * (x * x + y * y) +
        2 * ((a * c1 + b * c2) * x - (b * c1 - a * c2) * y) * z +
        (c1 * c1 + c2 * c2) * (z * z) + M * (r * r) * (z * z)) =
    (q * q - (a * a + b * b)) * (x * x) + (q * q - (a * a + b * b)) * (y * y) +
      (M * (q * q - r * r) - (c1 * c1 + c2 * c2)) * (z * z) +
      2 * 0 * x * y + 2 * (-(a * c1 + b * c2)) * x * z + 2 * (b * c1 - a * c2) * y * z
  have h0 : 2 * (0 : Int) * x * y = 0 := by rw [Int.mul_zero, ax_zero_mul, ax_zero_mul]
  have hxz : 2 * ((a * c1 + b * c2) * x - (b * c1 - a * c2) * y) * z =
      2 * (a * c1 + b * c2) * (x * z) - 2 * (b * c1 - a * c2) * (y * z) := by
    let env := envAt [a * c1 + b * c2, b * c1 - a * c2, x, y, z]
    let vP1 := PExpr.var 0; let vP2 := PExpr.var 1
    let vX := PExpr.var 2; let vY := PExpr.var 3; let vZ := PExpr.var 4
    exact pexpr_eq env
      (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.mul vP1 vX) (PExpr.mul vP2 vY))) vZ)
      (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.const 2) vP1) (PExpr.mul vX vZ))
        (PExpr.mul (PExpr.mul (PExpr.const 2) vP2) (PExpr.mul vY vZ))) rfl
  have hrxz : 2 * (-(a * c1 + b * c2)) * x * z = 2 * (-(a * c1 + b * c2)) * (x * z) :=
    ax_mul_assoc _ x z
  have hryz : 2 * (b * c1 - a * c2) * y * z = 2 * (b * c1 - a * c2) * (y * z) :=
    ax_mul_assoc _ y z
  rw [h0, Int.add_zero, hxz, hrxz, hryz]
  let env := envAt [q * q, a * a + b * b, r * r, c1 * c1 + c2 * c2, M,
    a * c1 + b * c2, b * c1 - a * c2, x * x, y * y, z * z, x * z, y * z]
  let vQ2 := PExpr.var 0; let vAB := PExpr.var 1; let vR2 := PExpr.var 2; let vC2 := PExpr.var 3
  let vM := PExpr.var 4; let vP1 := PExpr.var 5; let vP2 := PExpr.var 6
  let vXX := PExpr.var 7; let vYY := PExpr.var 8; let vZZ := PExpr.var 9
  let vXZ := PExpr.var 10; let vYZ := PExpr.var 11
  let rho := PExpr.sub vQ2 vAB
  exact pexpr_eq env
    (PExpr.sub
      (PExpr.mul vQ2 (PExpr.add (PExpr.add vXX vYY) (PExpr.mul vM vZZ)))
      (PExpr.add (PExpr.add (PExpr.add
        (PExpr.mul vAB (PExpr.add vXX vYY))
        (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.const 2) vP1) vXZ)
          (PExpr.mul (PExpr.mul (PExpr.const 2) vP2) vYZ)))
        (PExpr.mul vC2 vZZ))
        (PExpr.mul (PExpr.mul vM vR2) vZZ)))
    (PExpr.add (PExpr.add (PExpr.add (PExpr.add
      (PExpr.mul rho vXX) (PExpr.mul rho vYY))
      (PExpr.mul (PExpr.sub (PExpr.mul vM (PExpr.sub vQ2 vR2)) vC2) vZZ))
      (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.neg vP1)) vXZ))
      (PExpr.mul (PExpr.mul (PExpr.const 2) vP2) vYZ)) rfl

theorem curl_shear3_det3_eq (q a b c1 c2 r M : Int) :
    det3 (q * q - (a * a + b * b)) 0 (-(a * c1 + b * c2))
      (q * q - (a * a + b * b)) (b * c1 - a * c2)
      (M * (q * q - r * r) - (c1 * c1 + c2 * c2)) =
      (q * q - (a * a + b * b)) *
        (M * (q * q - (a * a + b * b)) * (q * q - r * r) -
          q * q * (c1 * c1 + c2 * c2)) := by
  have hdet0 : det3 (q * q - (a * a + b * b)) 0 (-(a * c1 + b * c2))
      (q * q - (a * a + b * b)) (b * c1 - a * c2)
      (M * (q * q - r * r) - (c1 * c1 + c2 * c2)) =
      (q * q - (a * a + b * b)) *
        ((q * q - (a * a + b * b)) * (M * (q * q - r * r) - (c1 * c1 + c2 * c2)) -
          ((-(a * c1 + b * c2)) * (-(a * c1 + b * c2)) +
            (b * c1 - a * c2) * (b * c1 - a * c2))) := by
    let env := envAt [q * q - (a * a + b * b), -(a * c1 + b * c2),
      b * c1 - a * c2, M * (q * q - r * r) - (c1 * c1 + c2 * c2)]
    let vR := PExpr.var 0; let vD := PExpr.var 1; let vE := PExpr.var 2; let vF := PExpr.var 3
    let z0 := PExpr.const 0
    exact pexpr_eq env
      (PExpr.add
        (PExpr.sub (PExpr.mul vR (PExpr.sub (PExpr.mul vR vF) (PExpr.mul vE vE)))
          (PExpr.mul z0 (PExpr.sub (PExpr.mul z0 vF) (PExpr.mul vD vE))))
        (PExpr.mul vD (PExpr.sub (PExpr.mul z0 vE) (PExpr.mul vR vD))))
      (PExpr.mul vR (PExpr.sub (PExpr.mul vR vF)
        (PExpr.add (PExpr.mul vD vD) (PExpr.mul vE vE)))) rfl
  have hbrah : (-(a * c1 + b * c2)) * (-(a * c1 + b * c2)) +
      (b * c1 - a * c2) * (b * c1 - a * c2) =
      (a * a + b * b) * (c1 * c1 + c2 * c2) := by
    let env := envAt [a, b, c1, c2]
    let vA := PExpr.var 0; let vB := PExpr.var 1; let vC1 := PExpr.var 2; let vC2 := PExpr.var 3
    let p1 := PExpr.neg (PExpr.add (PExpr.mul vA vC1) (PExpr.mul vB vC2))
    let p2 := PExpr.sub (PExpr.mul vB vC1) (PExpr.mul vA vC2)
    exact pexpr_eq env
      (PExpr.add (PExpr.mul p1 p1) (PExpr.mul p2 p2))
      (PExpr.mul (PExpr.add (PExpr.mul vA vA) (PExpr.mul vB vB))
        (PExpr.add (PExpr.mul vC1 vC1) (PExpr.mul vC2 vC2))) rfl
  rw [hdet0, hbrah]
  apply congrArg ((q * q - (a * a + b * b)) * ·)
  let env := envAt [q * q, a * a + b * b, r * r, c1 * c1 + c2 * c2, M]
  let vQ2 := PExpr.var 0; let vAB := PExpr.var 1; let vR2 := PExpr.var 2
  let vC2 := PExpr.var 3; let vM := PExpr.var 4
  let rho := PExpr.sub vQ2 vAB
  exact pexpr_eq env
    (PExpr.sub (PExpr.mul rho (PExpr.sub (PExpr.mul vM (PExpr.sub vQ2 vR2)) vC2))
      (PExpr.mul vAB vC2))
    (PExpr.sub (PExpr.mul (PExpr.mul vM rho) (PExpr.sub vQ2 vR2))
      (PExpr.mul vQ2 vC2)) rfl

theorem curl_shear3_lyapunov_decay {q a b c1 c2 r M x y z : Int}
    (hcurl : a * a + b * b < q * q)
    (hM : q * q * (c1 * c1 + c2 * c2) <
      M * (q * q - (a * a + b * b)) * (q * q - r * r))
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (a * x - b * y + c1 * z) * (a * x - b * y + c1 * z) +
      (b * x + a * y + c2 * z) * (b * x + a * y + c2 * z) +
      M * (r * z) * (r * z) <
    q * q * (x * x + y * y + M * (z * z)) := by
  have hrho : 0 < q * q - (a * a + b * b) := ax_pos_sub_iff.mpr hcurl
  have hd2 : 0 < (q * q - (a * a + b * b)) * (q * q - (a * a + b * b)) - 0 * 0 := by
    rw [ax_zero_mul, ax_sub_zero]
    exact ax_mul_pos hrho hrho
  have hd3 : 0 < det3 (q * q - (a * a + b * b)) 0 (-(a * c1 + b * c2))
      (q * q - (a * a + b * b)) (b * c1 - a * c2)
      (M * (q * q - r * r) - (c1 * c1 + c2 * c2)) := by
    rw [curl_shear3_det3_eq]
    exact ax_mul_pos hrho (ax_pos_sub_iff.mpr hM)
  apply ax_pos_sub_iff.mp
  rw [curl_shear3_lyapunov_form_eq]
  exact sylvester3_pos hrho hd2 hd3 hxyz

theorem curl_shear3_indefinite_below_threshold {q a b c1 c2 r M : Int}
    (hcurl : a * a + b * b < q * q)
    (hM : M * (q * q - (a * a + b * b)) * (q * q - r * r) <
      q * q * (c1 * c1 + c2 * c2)) :
    det3 (q * q - (a * a + b * b)) 0 (-(a * c1 + b * c2))
      (q * q - (a * a + b * b)) (b * c1 - a * c2)
      (M * (q * q - r * r) - (c1 * c1 + c2 * c2)) < 0 := by
  have hrho : 0 < q * q - (a * a + b * b) := ax_pos_sub_iff.mpr hcurl
  have hneg : M * (q * q - (a * a + b * b)) * (q * q - r * r) -
      q * q * (c1 * c1 + c2 * c2) < 0 := by
    have hpos : 0 < q * q * (c1 * c1 + c2 * c2) -
        M * (q * q - (a * a + b * b)) * (q * q - r * r) := ax_pos_sub_iff.mpr hM
    rw [← ax_neg_sub] at hpos
    exact ax_neg_lt_of_pos_neg hpos
  rw [curl_shear3_det3_eq]
  exact ax_mul_neg_of_pos_of_neg hrho hneg

end CurlSchur

/-! ### Axiom audit: EVERY domain theorem must report no axioms (`[]`) -/

#print axioms CurlSchur.sylvester2_pos
#print axioms CurlSchur.sylvester2_diag_pos
#print axioms CurlSchur.sylvester2_neg_witness
#print axioms CurlSchur.sylvester2_det_neg_of_neg_form
#print axioms CurlSchur.sylvester2_pd_iff
#print axioms CurlSchur.curl_gram_offdiag
#print axioms CurlSchur.curl_transpose_mul_eq_scale_id
#print axioms CurlSchur.curl_mul_transpose_eq_scale_id
#print axioms CurlSchur.curl_is_normal
#print axioms CurlSchur.curl_trace_det
#print axioms CurlSchur.curl_scaled_lyapunov_matrix
#print axioms CurlSchur.curl_energy_identity
#print axioms CurlSchur.curl_energy_decay
#print axioms CurlSchur.curl_energy_growth
#print axioms CurlSchur.curl_energy_neutral
#print axioms CurlSchur.curl_scaled_energy_decay
#print axioms CurlSchur.curl_scaled_energy_neutral
#print axioms CurlSchur.curl_scaled_energy_growth
#print axioms CurlSchur.curl_det_formula
#print axioms CurlSchur.curl_pow2_energy
#print axioms CurlSchur.curl_lyapunov_identity
#print axioms CurlSchur.curl_scaled_lyapunov_identity
#print axioms CurlSchur.curl_sq_sum_factor
#print axioms CurlSchur.curl_gram_dot
#print axioms CurlSchur.schur_d_lt_one
#print axioms CurlSchur.schur_margins_give_bounds
#print axioms CurlSchur.schur_margin_product_identity
#print axioms CurlSchur.schur_curl_disk_of_margins
#print axioms CurlSchur.schur_margins_of_curl_disk_m1
#print axioms CurlSchur.schur_margins_of_curl_disk_m2
#print axioms CurlSchur.schur_margins_of_curl_disk_m3
#print axioms CurlSchur.schur_boundary_not_stable
#print axioms CurlSchur.schur_scaled_pos_den
#print axioms CurlSchur.schur_scaled_bounds
#print axioms CurlSchur.schur_scaled_margin_product
#print axioms CurlSchur.schur_scaled_poly_pos_ge_one
#print axioms CurlSchur.schur_scaled_poly_pos_le_neg_one
#print axioms CurlSchur.schur_scaled_rational_root_in_unit_disk
#print axioms CurlSchur.schur_scaled_complex_root_modulus_lt_one
#print axioms CurlSchur.schur_curl_scaled_m2_identity
#print axioms CurlSchur.schur_curl_scaled_m3_identity
#print axioms CurlSchur.schur_curl_scaled_margins_iff
#print axioms CurlSchur.schur_scaled_boundary_not_stable
#print axioms CurlSchur.shear_general_schur_stable
#print axioms CurlSchur.shear_general_lyapunov_det
#print axioms CurlSchur.shear_general_lyapunov_sos
#print axioms CurlSchur.shear_general_lyapunov_decay
#print axioms CurlSchur.shear_half_lyapunov_det
#print axioms CurlSchur.shear_half_lyapunov_form_eq
#print axioms CurlSchur.shear_half_lyapunov_sos
#print axioms CurlSchur.shear_half_lyapunov_decay
#print axioms CurlSchur.shear_half_threshold_sharp
#print axioms CurlSchur.shear_half_identity_metric_indefinite
#print axioms CurlSchur.shear_half_transient_spike_e2
#print axioms CurlSchur.sylvester3_schur_identity
#print axioms CurlSchur.sylvester3_sos_identity
#print axioms CurlSchur.sylvester3_pos
#print axioms CurlSchur.sylvester3_nonneg
#print axioms CurlSchur.sylvester3_neg_witness_identity
#print axioms CurlSchur.sylvester3_neg_witness
#print axioms CurlSchur.sylvester3_pd_iff
#print axioms CurlSchur.curl_shear3_lyapunov_form_eq
#print axioms CurlSchur.curl_shear3_det3_eq
#print axioms CurlSchur.curl_shear3_lyapunov_decay
#print axioms CurlSchur.curl_shear3_indefinite_below_threshold
