import A383592

/-!
# Divisibility by every positive substring in arbitrary bases

This file only depends on the accompanying A383592.lean and Lean 4.8.0.
A383592.AllBases.totalCorrect concerns positive integers with no restriction
on the number of nonzero digits. A383592.AllBases.totalSquares gives the
eventual two-step law. Families.unbounded shows why exceptional digit strings
cannot be dropped. PrimePower.threeTests and PowerCoefficient.closed are
stronger conclusions for prime-power bases.
-/

/-!
Two-nonzero-digit divisibility in an arbitrary base.
Lean 4.8.0, no Mathlib.
-/
namespace A383592.BaseCount
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

/-- Write N = (a B^d + b) B^t. -/
def value (B a b d t : Nat) := (a*B^d+b)*B^t

/-- All nonzero substring values are among these three families. A substring
starting at zero has the same value as the substring with its initial
zeros removed. The first line contains only the first nonzero digit,
the second only the second, and the third contains both. -/
def substringDivisors (B a b d t : Nat) : Prop :=
  (∀ i, i < d → a*B^i ∣ value B a b d t) ∧
  (∀ i, i ≤ t → b*B^i ∣ value B a b d t) ∧
  (∀ i, i ≤ t → (a*B^d+b)*B^i ∣ value B a b d t)

def qualified (B a b d t : Nat) : Prop :=
  b ∣ a*B^d ∧ a*B^(d-1) ∣ b*B^t

instance (B a b d t : Nat) : Decidable (qualified B a b d t) := by
  unfold qualified
  infer_instance

theorem twoDigitCriterion (B a b d t : Nat) (hB : 0 < B) (hd : d > 0) :
    substringDivisors B a b d t ↔ qualified B a b d t := by
  have l : a*B^(d-1) ∣ a*B^d*B^t :=
    Nat.dvd_trans (Nat.mul_dvd_mul_left a (Nat.pow_dvd_pow _ (by omega)))
      (Nat.dvd_mul_right _ _)
  have left : a*B^(d-1) ∣ value B a b d t ↔ a*B^(d-1) ∣ b*B^t := by
    rw [value,Nat.add_mul,← Nat.dvd_add_iff_right l]
  have right : b*B^t ∣ value B a b d t ↔ b ∣ a*B^d := by
    rw [value,Nat.dvd_add_iff_left (Nat.dvd_refl b)]
    exact ⟨Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hB),
           fun hw => Nat.mul_dvd_mul_right hw _⟩
  constructor
  · intro h
    exact ⟨right.mp (h.2.1 t (by omega)),left.mp (h.1 (d-1) (by omega))⟩
  · rintro ⟨h1,h2⟩
    exact ⟨fun i hi => Nat.dvd_trans (Nat.mul_dvd_mul_left a
             (Nat.pow_dvd_pow _ (by omega))) (left.mpr h2),
           fun i hi => Nat.dvd_trans (Nat.mul_dvd_mul_left b
             (Nat.pow_dvd_pow _ hi)) (right.mpr h1),
           fun i hi => Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ hi)⟩

theorem tailBound {B a b d t : Nat} (ha : 0 < a) (hb : 0 < b)
    (hb' : b < B) (h : qualified B a b d t) : d ≤ t+1 := by
  have hB : 0 < B := by omega
  have he := Nat.le_of_dvd (Nat.mul_pos hb (Nat.pow_pos hB)) h.2
  have hl := Nat.le_mul_of_pos_left (B^(d-1)) ha
  have hr := Nat.mul_lt_mul_of_pos_right hb' (Nat.pow_pos (n:=t) hB)
  rw [Nat.mul_comm B,← Nat.pow_succ] at hr
  change b*B^t < B^(t+1) at hr
  by_cases hx : t+1 ≤ d-1
  · have hm := Nat.pow_le_pow_right hB hx
    omega
  · omega

theorem normalized {B a b d t : Nat} (hB : 0 < B) (hd : 0 < d) (hl : d ≤ t+1) :
    qualified B a b d t ↔ b ∣ a*B^d ∧ a ∣ b*B^(t+1-d) := by
  have eq : b*B^t = b*B^(t+1-d)*B^(d-1) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show t+1-d+(d-1)=t by omega]
  unfold qualified
  rw [eq]
  exact and_congr_right (fun _ =>
    ⟨Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hB),
     fun hw => Nat.mul_dvd_mul_right hw _⟩)

private theorem cancelCoprime {x y z : Nat}
    (h : x.gcd y = 1) (hd : x ∣ z*y) : x ∣ z := by
  have g := Nat.dvd_gcd (Nat.dvd_mul_left x z) hd
  rwa [Nat.gcd_mul_left, h, Nat.mul_one] at g

private theorem cancelPowers {x y z n : Nat}
    (h : x.gcd y = 1) (hd : x ∣ z*y^n) : x ∣ z := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hd
    exact ih (cancelCoprime h hd)

/-- A factor under the digit bound needs at most m copies of the base.
If gcd(a,B)>1, consume a single B and reduce a by at least a factor of 2. -/
theorem squeeze {B a x i m : Nat} (ha : 0 < a) (hle : a < 2^(m+1))
    (h : a ∣ x*B^i) : a ∣ x*B^m := by
  induction m generalizing a x i with
  | zero =>
    have he : a=1 := by omega
    rw [he]
    exact Nat.one_dvd _
  | succ m ih =>
    cases i with
    | zero =>
      have hx : a ∣ x := by simpa using h
      exact Nat.dvd_trans hx (Nat.dvd_mul_right _ _)
    | succ i =>
      by_cases hc : Nat.gcd a B = 1
      · exact Nat.dvd_trans (cancelPowers hc h) (Nat.dvd_mul_right _ _)
      have hg := Nat.gcd_pos_of_pos_left B ha
      have hg2 : 2 ≤ Nat.gcd a B := by omega
      obtain ⟨r,hr⟩ := Nat.gcd_dvd_left a B
      obtain ⟨c,hc⟩ := Nat.gcd_dvd_right a B
      have hrp : 0 < r := by
        by_cases h0 : r=0
        · simp [h0] at hr
          omega
        · omega
      have hl : r < 2^(m+1) := by
        have hge := Nat.mul_le_mul_right r hg2
        rw [Nat.pow_succ 2 (m+1)] at hle
        omega
      have hf : ∀ k, x*B^(k+1) = Nat.gcd a B * (x*c*B^k) := by
        intro k
        rw [Nat.pow_succ]
        calc x * (B ^ k * B) = x * (B ^ k * (Nat.gcd a B * c)) :=
                congrArg (fun y => x * (B ^ k * y)) hc
             _ = _ := by ac_rfl
      rw [hf] at h ⊢
      have hw : r ∣ x*c*B^i :=
        Nat.dvd_of_mul_dvd_mul_left hg (by rwa [← hr])
      have hz := Nat.mul_dvd_mul_left (Nat.gcd a B) (ih hrp hl hw)
      rwa [← hr] at hz

theorem stable {B a m : Nat} (ha : 0 < a) (hle : a < 2^(m+1))
    (x i : Nat) (hi : m ≤ i) : a ∣ x*B^i ↔ a ∣ x*B^m :=
  ⟨squeeze ha hle,fun h => Nat.dvd_trans h (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ hi))⟩

/-- The part of a left when all factors contributed by B^m have been removed. -/
def residue (B m a : Nat) := a / Nat.gcd a (B^m)

theorem residueMul (B m a : Nat) :
    residue B m a * Nat.gcd a (B^m) = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem residueDvd {a : Nat} (ha : 0 < a) (B m x : Nat) :
    a ∣ x*B^m ↔ residue B m a ∣ x := by
  constructor
  · intro h
    have hg := Nat.dvd_gcd (Nat.dvd_mul_left a x) h
    rw [Nat.gcd_mul_left] at hg
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left (B^m) ha)
      (by rwa [residueMul])
  · intro h
    have h' := Nat.mul_dvd_mul_right h (Nat.gcd a (B^m))
    rw [residueMul] at h'
    exact Nat.dvd_trans h' (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _))

theorem residueOrder {a B m : Nat} (ha : 0 < a) (ha' : a < 2^(m+1)) (b : Nat) :
    a ∣ b*B^m ↔ residue B m a ∣ residue B m b := by
  constructor
  · intro h
    apply (residueDvd ha B m _).mp
    apply squeeze (i:=m+m) ha ha'
    rw [Nat.pow_add, ← Nat.mul_assoc]
    apply Nat.dvd_trans h
    apply Nat.mul_dvd_mul_right
    have hd := Nat.mul_dvd_mul_left (residue B m b) (Nat.gcd_dvd_right b (B^m))
    rwa [residueMul] at hd
  · intro h
    apply (residueDvd ha B m _).mpr
    exact Nat.dvd_trans h ⟨_,(residueMul B m b).symm⟩

theorem sameResidue {a b B m : Nat} (ha : 0 < a) (ha' : a < 2^(m+1))
    (hb : 0 < b) (hb' : b < 2^(m+1)) :
    (b ∣ a*B^m ∧ a ∣ b*B^m) ↔ residue B m a = residue B m b := by
  rw [residueOrder hb hb' a, residueOrder ha ha' b]
  exact ⟨fun h => Nat.dvd_antisymm h.2 h.1, fun h => by rw [h]; exact ⟨Nat.dvd_refl _,Nat.dvd_refl _⟩⟩

theorem capExponent {a B m : Nat} (ha : 0 < a) (hle : a < 2^(m+1)) (x i : Nat) :
    a ∣ x*B^i ↔ a ∣ x*B^(min i m) := by
  by_cases h : i ≤ m
  · rw [Nat.min_eq_left h]
  · have h' : m ≤ i := by omega
    rw [Nat.min_eq_right h']
    exact stable ha hle x i h'

/-- Sum f(1)+...+f(n), so the positive digits use n = B-1. -/
def sumPos : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => sumPos n f + f (n+1)

theorem sumCongr {n : Nat} {f g : Nat → Nat}
    (h : ∀ x, 0 < x → x ≤ n → f x = g x) : sumPos n f = sumPos n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPos,sumPos,h (n+1) (by omega) (by omega),
        ih (fun i hi hj => h i hi (by omega))]

/-- d is the distance between nonzero digits and t counts the terminal zeros. -/
def pairCount (B d t : Nat) :=
  sumPos (B-1) fun a => sumPos (B-1) fun b =>
    if qualified B a b d t then 1 else 0

/-- The sum counts all (a,b,d,t) with 1 ≤ a,b < B, d ≥ 1,
d+t+1 = n, and qualified B a b d t. -/
def twoCount (B n : Nat) :=
  sumPos (n-1) fun d => pairCount B d (n-1-d)

/-- K is the number of ordered digit pairs with the same residual part.
Equivalently it is the sum of the squared sizes of the residual classes. -/
def K (B m : Nat) :=
  sumPos (B-1) fun a => sumPos (B-1) fun b =>
    if residue B m a = residue B m b then 1 else 0

theorem sumZero (n : Nat) : sumPos n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumPos,ih]

theorem pairFixed {B m d e t s : Nat} (hB : 2 ≤ B) (hmax : B ≤ 2^(m+1))
    (hd : 0 < d) (he : 0 < e)
    (hcap : min d m = min e m)
    (hpos : d ≤ t+1 ↔ e ≤ s+1)
    (hrem : min (t+1-d) m = min (s+1-e) m) :
    pairCount B d t = pairCount B e s := by
  apply sumCongr
  intro a ha ha'
  apply sumCongr
  intro b hb hb'
  have hB' : 0 < B := by omega
  have hx : qualified B a b d t ↔ qualified B a b e s := by
    by_cases h : d ≤ t+1
    · rw [normalized hB' hd h, normalized hB' he (hpos.mp h),
        capExponent (m:=m) hb (by omega) a d,capExponent (m:=m) hb (by omega) a e,
        capExponent (m:=m) ha (by omega) b (t+1-d),capExponent (m:=m) ha (by omega) b (s+1-e),
        hcap,hrem]
    · exact ⟨fun ht => False.elim (h (tailBound ha hb (by omega) ht)),
             fun hs => False.elim (h (hpos.mpr (tailBound ha hb (by omega) hs)))⟩
  simp only [hx]

theorem pairZero {B d t : Nat} (h : t+1 < d) : pairCount B d t = 0 := by
  have h1 : pairCount B d t = (sumPos (B-1) fun _ => sumPos (B-1) fun _ => 0) := by
    apply sumCongr
    intro a ha _
    apply sumCongr
    intro b hb hb'
    have hn : ¬qualified B a b d t := fun hw =>
      Nat.not_le_of_gt h (tailBound ha hb (by omega) hw)
    simp [hn]
  rw [h1]
  simp only [sumZero]

theorem fullPair {B m t : Nat} (hB : 2 ≤ B) (hmax : B ≤ 2^(m+1))
    (hm : 0 < m) (ht : 2*m ≤ t+1) :
    pairCount B m t = K B m := by
  apply sumCongr
  intro a ha ha'
  apply sumCongr
  intro b hb hb'
  have hx : qualified B a b m t ↔ residue B m a = residue B m b := by
    rw [normalized (by omega) hm (by omega),
        stable (m:=m) ha (by omega) b (t+1-m) (by omega)]
    exact sameResidue ha (by omega) hb (by omega)
  simp only [hx]

/-- Insert one new term at position m, without disturbing the earlier positions. -/
private theorem shifted {r m K : Nat} {f g : Nat → Nat}
    (hm : 0 < m) (hr : m ≤ r+1)
    (hp : ∀ i, 0 < i → i < m → g i = f i)
    (hc : g m = K)
    (hs : ∀ i, m ≤ i → i ≤ r → g (i+1) = f i) :
    sumPos (r+1) g = sumPos r f + K := by
  induction r with
  | zero =>
    obtain rfl : m=1 := by omega
    change 0 + g 1 = 0 + K
    rw [hc]
  | succ r ih =>
    by_cases e : m = r+2
    · subst m
      rw [sumPos,hc,sumCongr (f:=g) (g:=f) (n:=r+1) (fun i hi hj => hp i hi (by omega))]
    have hi := ih (by omega) (fun i hi hj => hs i hi (by omega))
    change sumPos (r+1) g + g (r+1+1) = sumPos r f + f (r+1) + K
    rw [hi, hs (r+1) (by omega) (by omega)]
    omega

/-- Above the explicit threshold n ≥ 3m−2, every two additional places
contribute exactly one parameter choice per matching ordered digit pair. -/
theorem twoStep {B m : Nat} (hB : 2 ≤ B) (hm : 0 < m) (hmax : B ≤ 2^(m+1))
    (n : Nat) (hn : 3*m ≤ n+2) :
    twoCount B (n+2) = twoCount B n + K B m := by
  obtain ⟨r,rfl⟩ : ∃ r, n=r+1 := ⟨n-1,by omega⟩
  let f := fun d => pairCount B d (r-d)
  let g := fun d => pairCount B d (r+2-d)
  have hp : ∀ i, 0 < i → i < m → g i = f i := by
    intro i hi hj
    apply pairFixed hB hmax <;> omega
  have hc : g m = K B m := by
    apply fullPair hB hmax hm
    omega
  have hs : ∀ i, m ≤ i → i ≤ r → g (i+1) = f i := by
    intro i hi hj
    apply pairFixed hB hmax <;> omega
  have hz : g (r+2) = 0 := by
    apply pairZero
    omega
  change sumPos (r+2) g = sumPos r f + K B m
  rw [sumPos,hz,Nat.add_zero,shifted hm (by omega : m ≤ r+1) hp hc hs]

theorem digitCap (B : Nat) : B ≤ 2^(B+1) := by
  have h : ∀ j : Nat, j+1 ≤ 2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ]
      omega
  exact Nat.le_trans (by omega : B ≤ B+1+1) (h (B+1))

/-- The canonical value uses m=B, which is always sufficient. -/
def stepConstant (B : Nat) := K B B

theorem constantEq {B m : Nat} (hB : 2 ≤ B) (hm : 0 < m) (hmax : B ≤ 2^(m+1)) :
    stepConstant B = K B m := by
  unfold stepConstant
  have h1 := twoStep hB hm hmax (3*B+3*m) (by omega)
  have h2 := twoStep hB (by omega : 0 < B) (digitCap B) (3*B+3*m) (by omega)
  omega

theorem twoStepCanonical {B m : Nat} (hB : 2 ≤ B) (hm : 0 < m) (hmax : B ≤ 2^(m+1))
    (n : Nat) (hn : 3*m ≤ n+2) :
    twoCount B (n+2) = twoCount B n + stepConstant B := by
  rw [constantEq hB hm hmax,twoStep hB hm hmax n hn]

theorem eventual {B : Nat} (hB : 2 ≤ B) :
    ∃ N, ∀ n ≥ N, twoCount B (n+2) = twoCount B n + stepConstant B := by
  exact ⟨3*B-2,fun n hn =>
    twoStepCanonical hB (by omega : 0 < B) (digitCap B) n (by omega)⟩

theorem residueBounds {a : Nat} (ha : 0 < a) (B m : Nat) :
    0 < residue B m a ∧ residue B m a ≤ a := by
  have he := residueMul B m a
  have hp : 0 < residue B m a := by
    by_cases hz : residue B m a = 0
    · rw [hz,Nat.zero_mul] at he
      omega
    · omega
  exact ⟨hp,Nat.le_of_dvd ha ⟨_,he.symm⟩⟩

theorem residueCoprime {B a m : Nat} (ha : 0 < a) (ha' : a < 2^(m+1)) :
    Nat.gcd (residue B m a) B = 1 := by
  let g := Nat.gcd (residue B m a) B
  have hr := (residueBounds ha B m).1
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  obtain ⟨x,hx⟩ := Nat.gcd_dvd_left (residue B m a) B
  have hd : a ∣ (residue B m a)*B^m :=
    (residueDvd ha B m _).mpr (Nat.dvd_refl _)
  have hs : residue B m a ∣ x := by
    apply (residueDvd ha B m x).mp
    apply squeeze (i:=m+1) ha ha'
    rw [Nat.pow_succ,Nat.mul_comm (B^m), ← Nat.mul_assoc]
    apply Nat.dvd_trans hd
    apply Nat.mul_dvd_mul_right
    have hg := Nat.mul_dvd_mul_left x (Nat.gcd_dvd_right (residue B m a) B)
    rw [Nat.mul_comm x, ← hx] at hg
    exact hg
  have hp : 0 < x := by
    by_cases hz : x=0
    · rw [hz,Nat.mul_zero] at hx
      omega
    · omega
  have hl := Nat.le_of_dvd hp hs
  change residue B m a = g*x at hx
  change g=1
  by_cases hk : 2 ≤ g
  · have hi := Nat.mul_le_mul_right x hk
    omega
  · omega

private theorem sumAdd (n : Nat) (f g : Nat → Nat) :
    sumPos n f + sumPos n g = sumPos n (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPos,sumPos,sumPos, ← ih]
    omega

private theorem sumSwap (n k : Nat) (f : Nat → Nat → Nat) :
    sumPos n (fun i => sumPos k (f i)) = sumPos k (fun j => sumPos n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumPos,sumZero]
  | succ n ih =>
    rw [sumPos,ih,sumAdd]
    rfl

private theorem sumPick {n t : Nat} (hp : 0 < t) (hl : t ≤ n) (f : Nat → Nat) :
    sumPos n (fun i => if t = i then f i else 0) = f t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumPos]
    by_cases h : t=n+1
    · have hz : sumPos n (fun i => if t = i then f i else 0) =
          sumPos n (fun _ => 0) := by
        apply sumCongr
        intro i _ hi
        rw [if_neg (by omega)]
      rw [hz,sumZero,if_pos h,Nat.zero_add,h]
    · rw [if_neg h,ih (by omega),Nat.add_zero]

private theorem sumTimes (n t c : Nat) (f : Nat → Nat) :
    sumPos n (fun i => if f i = t then c else 0) =
      sumPos n (fun i => if f i = t then 1 else 0) * c := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [sumPos,sumPos,ih,Nat.add_mul]
    split <;> simp

/-- The size of the class of digits whose part coprime to B is r.
The stated interpretation uses B ≤ 2^(m+1). -/
def classSize (B m r : Nat) :=
  sumPos (B-1) fun a => if residue B m a = r then 1 else 0

theorem sumSquares (B m : Nat) :
    K B m = sumPos (B-1) (fun r => (classSize B m r)^2) := by
  let F := fun a r => if residue B m a = r then classSize B m r else 0
  calc
    K B m = sumPos (B-1) (fun a => sumPos (B-1) (F a)) := by
      apply sumCongr
      intro a ha ha'
      obtain ⟨hp,hl⟩ := residueBounds ha B m
      have hu : residue B m a ≤ B-1 := by omega
      dsimp only [F]
      rw [sumPick hp hu (classSize B m)]
      apply sumCongr
      intro b _ _
      simp only [eq_comm]
    _ = sumPos (B-1) (fun r => sumPos (B-1) (fun a => F a r)) :=
      sumSwap _ _ F
    _ = sumPos (B-1) (fun r => (classSize B m r)^2) := by
      apply sumCongr
      intro r _ _
      rw [Nat.pow_two]
      exact sumTimes _ r _ (residue B m)

theorem twoStepSquares {B m : Nat} (hB : 2 ≤ B) (hm : 0 < m) (hmax : B ≤ 2^(m+1))
    (n : Nat) (hn : 3*m ≤ n+2) :
    twoCount B (n+2) =
      twoCount B n + sumPos (B-1) (fun r => (classSize B m r)^2) := by
  rw [twoStep hB hm hmax n hn,sumSquares]

theorem decimalK : stepConstant 10 = 31 := by
  rw [constantEq (B:=10) (m:=3) (by decide) (by decide) (by decide)]
  decide

end A383592.BaseCount

/-!
Certification for actual digit words.  The previous arithmetic tests here
become equivalent to divisibility by every nonempty, positive factor.
-/
namespace A383592.BaseCount
open DigitFactors
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-- A word with two indicated nonzero digits and i zeros between them. -/
def two (a b i t : Nat) : List Nat := a :: (zeros i ++ b :: zeros t)

theorem twoValue (B a b i t : Nat) :
    DigitFactors.read B (two a b i t) = value B a b (i+1) t := by
  unfold two value
  rw [DigitFactors.read,readAppend,readZero,DigitFactors.read,readZero,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
      List.length_append,lenZero,List.length_cons,lenZero,Nat.add_mul,Nat.mul_assoc,
      ← Nat.pow_add,show i+(t+1)=i+1+t by omega]

private theorem zeroWord {s : List Nat} (h : weight s = 0) :
    s = zeros s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a = 0
    · subst a
      exact congrArg (List.cons 0) (ih (by simpa [weight] using h))
    · simp [weight,he] at h; omega

private theorem splitZeros {i : Nat} {w s r : List Nat}
    (e : zeros i ++ w = s ++ r) :
    (s = zeros s.length ∧ s.length ≤ i) ∨
    ∃ v, s = zeros i ++ v ∧ w = v ++ r := by
  induction i generalizing s with
  | zero => exact Or.inr ⟨s,rfl,e⟩
  | succ i ih =>
    cases s with
    | nil => exact Or.inl ⟨rfl,Nat.zero_le _⟩
    | cons a s =>
      rw [zeros,List.cons_append,List.cons_append,List.cons.injEq] at e
      rcases e with ⟨rfl,e⟩
      rcases ih e with ⟨h,h'⟩|⟨v,h,h'⟩
      · exact Or.inl ⟨congrArg (List.cons 0) h,Nat.succ_le_succ h'⟩
      · exact Or.inr ⟨v,congrArg (List.cons 0) h,h'⟩

private theorem zeroPrefix {i : Nat} {s r : List Nat} (e : zeros i = s ++ r) :
    s = zeros s.length ∧ s.length ≤ i := by
  have hw := congrArg weight e
  have hl := congrArg List.length e
  rw [wtZero,wtAppend] at hw
  rw [lenZero,List.length_append] at hl
  exact ⟨zeroWord (by omega),by omega⟩

private theorem onePrefix {B i a : Nat} {s r : List Nat}
    (e : a :: zeros i = s ++ r) (hs : 0 < DigitFactors.read B s) :
    ∃ j, j ≤ i ∧ DigitFactors.read B s = a*B^j := by
  cases s with
  | nil => simp [DigitFactors.read] at hs
  | cons b s =>
    rw [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,ht⟩ := e
    obtain ⟨he,hl⟩ := zeroPrefix ht
    exact ⟨s.length,hl,by rw [he,DigitFactors.read,readZero,lenZero,Nat.add_zero]⟩

private theorem oneFactor {B i a : Nat} {l s r : List Nat}
    (e : a :: zeros i = l ++ s ++ r) (hs : 0 < DigitFactors.read B s) :
    ∃ j, j ≤ i ∧ DigitFactors.read B s = a*B^j := by
  cases l with
  | nil => exact onePrefix e hs
  | cons b l =>
    rw [List.cons_append,List.cons_append,List.cons.injEq] at e
    have hw := congrArg weight e.2
    rw [wtZero,wtAppend,wtAppend] at hw
    have he := zeroWord (s:=s) (by omega)
    rw [he,readZero] at hs
    contradiction

theorem goodOne (B a i : Nat) : good B (a :: zeros i) := by
  intro l s r e hs
  obtain ⟨j,hj,he⟩ := oneFactor e hs
  rw [he,DigitFactors.read,readZero,lenZero,Nat.add_zero]
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ hj)

private theorem skipZeros {B i : Nat} {w l s r : List Nat}
    (e : zeros i ++ w = l ++ s ++ r) (hs : 0 < DigitFactors.read B s) :
    ∃ u v, w = u ++ v ++ r ∧ DigitFactors.read B s = DigitFactors.read B v := by
  induction i generalizing l s with
  | zero => exact ⟨l,s,e,rfl⟩
  | succ i ih =>
    cases l with
    | nil =>
      cases s with
      | nil => simp [DigitFactors.read] at hs
      | cons a s =>
        simp only [zeros,List.cons_append,List.nil_append,List.cons.injEq] at e
        obtain ⟨rfl,e⟩ := e
        simp only [DigitFactors.read,Nat.zero_mul,Nat.zero_add] at hs ⊢
        exact ih (l:=[]) e hs
    | cons a l =>
      rw [zeros,List.cons_append,List.cons_append,List.cons_append,List.cons.injEq] at e
      exact ih e.2 hs

theorem goodTwo (B a b i t : Nat) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) :
    good B (two a b i t) ↔ qualified B a b (i+1) t := by
  constructor
  · intro h
    have h1 := h [] (a :: zeros i) (b :: zeros t) rfl
    have h2 := h (a :: zeros i) (b :: zeros t) [] (by simp [two])
    rw [twoValue,DigitFactors.read,readZero,lenZero,Nat.add_zero] at h1 h2
    have h1' := h1 (Nat.mul_pos ha (Nat.pow_pos hB))
    have h2' := h2 (Nat.mul_pos hb (Nat.pow_pos hB))
    have hd := Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hB) h2'
    refine ⟨(Nat.dvd_add_iff_left (Nat.dvd_refl b)).mpr hd,?_⟩
    rw [value,Nat.add_mul] at h1'
    exact (Nat.dvd_add_iff_right (Nat.dvd_trans
      (Nat.mul_dvd_mul_left a (Nat.pow_dvd_pow B (Nat.le_succ i)))
      (Nat.dvd_mul_right _ _))).mpr h1'
  · intro h l s r e hs
    have hg := (twoDigitCriterion B a b (i+1) t hB (by omega)).mpr h
    rw [twoValue]
    cases l with
    | nil =>
      cases s with
      | nil => simp [DigitFactors.read] at hs
      | cons c s =>
        simp only [two,List.nil_append,List.cons_append,List.cons.injEq] at e
        obtain ⟨rfl,ee⟩ := e
        rcases splitZeros ee with ⟨hw,hl⟩|⟨v,hv,he⟩
        · rw [hw,DigitFactors.read,readZero,lenZero,Nat.add_zero]
          exact hg.1 _ (by omega)
        · cases v with
          | nil =>
            rw [hv,List.append_nil,DigitFactors.read,readZero,lenZero,Nat.add_zero]
            exact hg.1 _ (by omega)
          | cons c v =>
            rw [List.cons_append,List.cons.injEq] at he
            obtain ⟨rfl,htt⟩ := he
            obtain ⟨hv',hl⟩ := zeroPrefix htt
            rw [hv,hv']
            change DigitFactors.read B (two a b i v.length) ∣ _
            rw [twoValue]
            exact hg.2.2 _ hl
    | cons c l =>
      simp only [two,List.cons_append,List.cons.injEq] at e
      obtain ⟨u,v,ev,hs'⟩ := skipZeros e.2 hs
      obtain ⟨j,hj,he⟩ := oneFactor ev (hs' ▸ hs)
      rw [hs',he]
      exact hg.2.1 _ hj

theorem classify {B : Nat} (w : List Nat) (hc : canonical B w) (hw : weight w ≤ 2) :
    good B w ↔
    (∃ a t, 0 < a ∧ a < B ∧ w = a :: zeros t) ∨
    (∃ a b i t, 0 < a ∧ a < B ∧ 0 < b ∧ b < B ∧
       w = two a b i t ∧ qualified B a b (i+1) t) := by
  constructor
  · intro h
    have hw : weight w = 1 ∨ weight w = 2 := by
      have hpos : 0 < weight w := by
        obtain ⟨_,a,u,rfl,ha⟩ := hc
        rw [weight,if_neg (Nat.ne_of_gt ha)]
        omega
      omega
    obtain ⟨hd,a,v,rfl,ha⟩ := hc
    obtain ⟨ha',hv⟩ := digitsCons hd
    rw [weight, if_neg (Nat.ne_of_gt ha)] at hw
    rcases hw with h1|h2
    · exact Or.inl ⟨a,v.length,ha,ha',congrArg (List.cons a) (zeroWord (by omega))⟩
    obtain ⟨i,b,u,hv',hb⟩ := getSecond (w:=v) (by omega)
    subst v
    have hb' := (digitsCons (digitsSplit hv).2).1
    rw [wtAppend,wtZero,weight,if_neg (Nat.ne_of_gt hb)] at h2
    have he := zeroWord (s:=u) (by omega)
    refine Or.inr ⟨a,b,i,u.length,ha,ha',hb,hb',?_,?_⟩
    · exact congrArg (fun s => a :: (zeros i ++ b :: s)) he
    · apply (goodTwo B a b i u.length (by omega) ha hb).mp
      exact (congrArg (fun s => good B (a :: (zeros i ++ b :: s))) he).mp h
  · rintro (⟨a,t,_,_,rfl⟩|⟨a,b,i,t,ha,_,hb,_,rfl,h⟩)
    · exact goodOne B a t
    · exact (goodTwo B a b i t (by omega) ha hb).mpr h

theorem oneInj {a t c u : Nat} (h : a::zeros t = c::zeros u) :
    a=c ∧ t=u := by
  obtain ⟨h1,h2⟩ := List.cons.inj h
  have hl := congrArg List.length h2
  rw [lenZero,lenZero] at hl
  exact ⟨h1,hl⟩

theorem twoInj {a b i t c e j u : Nat} (hb : 0 < b) (he : 0 < e)
    (h : two a b i t = two c e j u) : a=c ∧ b=e ∧ i=j ∧ t=u := by
  obtain ⟨h1,h2⟩ := List.cons.inj h
  have heq : i=j ∧ b=e ∧ t=u := by
    clear h
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact ⟨rfl,oneInj h2⟩
      | succ j =>
        have hz : b=0 := (List.cons.inj h2).1
        omega
    | succ i ih =>
      cases j with
      | zero =>
        have hz : 0=e := (List.cons.inj h2).1
        omega
      | succ j =>
        obtain ⟨hj,hw⟩ := ih (j:=j) (List.cons.inj h2).2
        exact ⟨congrArg Nat.succ hj,hw⟩
  exact ⟨h1,heq.2.1,heq.1,heq.2.2⟩

theorem oneNeTwo {a t c b i u : Nat} (hb : 0 < b) :
    a :: zeros t ≠ two c b i u := by
  intro h
  have hw := congrArg weight (List.cons.inj h).2
  rw [wtZero,wtAppend,wtZero,weight,if_neg (Nat.ne_of_gt hb),wtZero] at hw
  omega

theorem twoLength (a b i t : Nat) : (two a b i t).length = i+t+2 := by
  simp [two]
  omega

private theorem zerosDigit {B : Nat} (hB : 0 < B) (t : Nat) : digits B (zeros t) := by
  induction t with
  | zero => simp [digits,zeros]
  | succ t ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    · exact ih a h

theorem oneCanonical {B a t : Nat} (ha : 0 < a) (ha' : a < B) :
    canonical B (a :: zeros t) := by
  refine ⟨?_,a,zeros t,rfl,ha⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ha'
  · exact zerosDigit (B:=B) (by omega) t x h

theorem twoCanonical {B a b i t : Nat} (ha : 0 < a) (ha' : a < B)
    (hb' : b < B) : canonical B (two a b i t) := by
  refine ⟨?_,a,_,rfl,ha⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ha'
  induction i with
  | zero =>
    rcases List.mem_cons.mp h with rfl|h3
    · exact hb'
    · exact zerosDigit (B:=B) (by omega) t x h3
  | succ i ih =>
    rcases List.mem_cons.mp h with rfl|h3
    · omega
    · exact ih (List.mem_cons.mpr (Or.inr h3)) h3

end A383592.BaseCount

/-!
Enumerating the weight ≤ 2 part of the general base problem.
The same Enumeration.distinct and Enumeration.hasSize are used here
as in the decimal enumeration.
-/
namespace A383592.BaseCardinality
open DigitFactors A383592.BaseCount Enumeration
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Count of good words with one or two positive digits. -/
def count (B n : Nat) := if n=0 then 0 else B-1+twoCount B n

theorem lenBaseBlocks {α : Type} {n : Nat} {f : Nat → List α} :
    (blocks n f).length = sumPos n (fun i => (f i).length) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [blocks,List.length_append,ih,sumPos]

theorem sumOnes (n : Nat) : sumPos n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumPos,ih]

def singles (B t : Nat) := blocks (B-1) (fun a => [a :: zeros t])

def entries (B a d t : Nat) := blocks (B-1) (fun b =>
  if qualified B a b d t then [two a b (d-1) t] else [])

def pairs (B d t : Nat) := blocks (B-1) (fun a => entries B a d t)
def doubles (B n : Nat) := blocks (n-1) (fun d => pairs B d (n-1-d))

def words (B n : Nat) : List (List Nat) :=
  if n=0 then [] else singles B (n-1) ++ doubles B n

theorem memSingles {B : Nat} {w : List Nat} {t : Nat} :
    w ∈ singles B t ↔ ∃ a, 0<a ∧ a≤(B-1) ∧ w = a :: zeros t := by
  simp [singles,memBlocks]

theorem memEntry {B : Nat} {w : List Nat} {a b d t : Nat} :
    w ∈ (if qualified B a b d t then [two a b (d-1) t] else []) ↔
      w = two a b (d-1) t ∧ qualified B a b d t := by
  by_cases h : qualified B a b d t <;> simp [h]

theorem memEntries {B : Nat} {w : List Nat} {a d t : Nat} :
    w ∈ entries B a d t ↔ ∃ b, 0<b ∧ b≤(B-1) ∧ w = two a b (d-1) t ∧ qualified B a b d t := by
  simp only [entries,memBlocks,memEntry]

theorem memPairs {B : Nat} {w : List Nat} {d t : Nat} :
    w ∈ pairs B d t ↔ ∃ a, 0<a ∧ a≤(B-1) ∧ ∃ b, 0<b ∧ b≤(B-1) ∧
      w = two a b (d-1) t ∧ qualified B a b d t := by
  simp only [pairs,memBlocks,memEntries]

theorem lenWords (B n : Nat) : (words B n).length = count B n := by
  by_cases h : n=0
  · simp [words,count,h]
  rw [words,if_neg h,count,if_neg h,List.length_append]
  have hs : (singles B (n-1)).length = (B-1) := by simp [singles,lenBaseBlocks,sumOnes]
  rw [hs,doubles,lenBaseBlocks,twoCount]
  apply congrArg (Nat.add (B-1))
  apply sumCongr
  intro d _ _
  rw [pairs,lenBaseBlocks,pairCount]
  apply sumCongr
  intro a _ _
  rw [entries,lenBaseBlocks]
  apply sumCongr
  intro b _ _
  split <;> rfl

theorem distinctPairs (B d t : Nat) : distinct (pairs B d t) := by
  refine distinctBlocks (n:=(B-1)) (f:=fun a => entries B a d t) ?_ ?_
  · intro a _ _
    refine distinctBlocks (n:=(B-1)) (f:=fun b => if qualified B a b d t then [two a b (d-1) t] else []) ?_ ?_
    · intro b _ _
      dsimp only
      split <;> simp
    · intro i j hi hj _ w h h'
      have he := (memEntry.mp h).1.symm.trans (memEntry.mp h').1
      have hf := (twoInj hi (Nat.lt_trans hi hj) he).2.1
      omega
  · intro i j _ hj _ w h h'
    obtain ⟨b,hb,_,hw,_⟩ := memEntries.mp h
    obtain ⟨c,hc,_,hw',_⟩ := memEntries.mp h'
    have hf := (twoInj hb hc (hw.symm.trans hw')).1
    omega

theorem distinctWords (B n : Nat) : distinct (words B n) := by
  rw [words]
  split
  · exact .nil
  refine distinctAppend (p:=singles B (n-1)) (q:=doubles B n) ?_ ?_ ?_
  · refine distinctBlocks (n:=(B-1)) (f:=fun a => [a :: zeros (n-1)]) ?_ ?_
    · intro a _ _
      simp
    · intro i j _ hj _ w h h'
      simp at h h'
      have hf := (oneInj (h.symm.trans h')).1
      omega
  · refine distinctBlocks (n:=n-1) (f:=fun d => pairs B d (n-1-d)) ?_ ?_
    · intro i _ _
      exact distinctPairs B _ _
    · intro i j hi hj _ w h h'
      obtain ⟨a,_,_,b,hb,_,hw,_⟩ := memPairs.mp h
      obtain ⟨c,_,_,e,he,_,hw',_⟩ := memPairs.mp h'
      have hf := (twoInj hb he (hw.symm.trans hw')).2.2.1
      omega
  · intro w h h'
    obtain ⟨_,_,_,hw⟩ := memSingles.mp h
    obtain ⟨d,_,_,hm⟩ := memBlocks.mp h'
    obtain ⟨_,_,_,_,hb,_,hw',_⟩ := memPairs.mp hm
    exact oneNeTwo hb (hw.symm.trans hw')

theorem memWords {B n : Nat} {w : List Nat} (hB : 0 < B) :
    w ∈ words B n ↔ canonical B w ∧ w.length = n ∧ good B w ∧ weight w ≤ 2 := by
  rw [words]
  by_cases h : n = 0
  · rw [if_pos h]
    constructor
    · simp
    · rintro ⟨⟨_,_,_,rfl,_⟩,hl,_⟩
      simp [h] at hl
  rw [if_neg h,memAppend]
  constructor
  · rintro (h1|h2)
    · obtain ⟨a,ha,ha',rfl⟩ := memSingles.mp h1
      exact ⟨oneCanonical ha (by omega),by rw [List.length_cons,lenZero]; omega,goodOne B _ _,by simp [weight,Nat.ne_of_gt ha]⟩
    · obtain ⟨d,hd,hd',hm⟩ := memBlocks.mp h2
      obtain ⟨a,ha,ha',b,hb,hb',rfl,hq⟩ := memPairs.mp hm
      refine ⟨twoCanonical ha (by omega) (by omega),by rw [twoLength]; omega,?_,?_⟩
      · apply (goodTwo B _ _ _ _ hB ha hb).mpr
        rwa [Nat.sub_add_cancel hd]
      · simp [two,weight,wtAppend,Nat.ne_of_gt ha,Nat.ne_of_gt hb]
  · rintro ⟨hc,hl,hg,hw⟩
    rcases (classify _ hc hw).mp hg with ⟨a,ha0,ha,ha',rfl⟩|⟨a,b,i,t,ha,ha',hb,hb',rfl,hq⟩
    · rw [List.length_cons,lenZero] at hl
      exact Or.inl (memSingles.mpr ⟨a,ha,by omega,by rw [show n-1=ha0 by omega]⟩)
    · rw [twoLength] at hl
      refine Or.inr (memBlocks.mpr ⟨i+1,by omega,by omega,?_⟩)
      rw [show n-1-(i+1)=t by omega]
      exact memPairs.mpr ⟨a,ha,by omega,b,hb,by omega,rfl,hq⟩

/-- Literal OEIS membership and length, with no reference to the parameters. -/
def memberAt (B n m : Nat) : Prop :=
  0 < m ∧ ∃ w, canonical B w ∧ w.length = n ∧ DigitFactors.read B w = m ∧
    everyExpansionDivides B m w ∧ weight w ≤ 2

theorem exactCount {B : Nat} (hB : 0 < B) (n : Nat) : hasSize (memberAt B n) (count B n) := by
  refine ⟨(words B n).map (DigitFactors.read B),?_,?_,by rw [List.length_map,lenWords]⟩
  · apply distinctMap (distinctWords B n)
    intro a ha b hb he
    exact canonicalUnique hB ((memWords hB).mp ha).1 ((memWords hB).mp hb).1 he
  · intro m
    rw [List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hc,hl,hg,hwgt⟩ := (memWords hB).mp hw
      exact ⟨readPositive hc,w,hc,hl,rfl,(literalIff hc.1 rfl).mpr hg,hwgt⟩
    · rintro ⟨_,w,hc,hl,he,hg,hwgt⟩
      exact ⟨w,(memWords hB).mpr ⟨hc,hl,(literalIff hc.1 he).mp hg,hwgt⟩,he⟩

theorem exactWordCount {B : Nat} (hB : 0 < B) (n : Nat) :
    hasSize (fun w => canonical B w ∧ w.length = n ∧ good B w ∧ weight w ≤ 2) (count B n) :=
  ⟨words B n,distinctWords B n,fun _ => memWords hB,lenWords B n⟩

theorem countStep {B m : Nat} (hB : 2 ≤ B) (hm : 0 < m) (hmax : B ≤ 2^(m+1))
    (n : Nat) (hn : 3*m ≤ n+2) :
    count B (n+2) = count B n + stepConstant B := by
  have hn' : n ≠ 0 := by omega
  rw [count,if_neg (by omega : n+2 ≠ 0),count,if_neg hn',twoStepCanonical hB hm hmax n hn,Nat.add_assoc]

end A383592.BaseCardinality

/-!
For B ≤ 2^m the part up to the last nonzero digit of every exceptional
word (at least three nonzero digits) has length at most m^2.
-/
namespace A383592.Bounds
open DigitFactors
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Remove the suffix divisor and retain the small positive error h. -/
theorem isolate {B a b d k y t : Nat} (c : Cut B a b d k y t) :
    ∃ z h, 0 < h ∧ h < z ∧ a*B^d = b*z+h ∧ z*y=h*B^k ∧
      a*B^d+b ∣ h*B^(k+t) := by
  have hB := Nat.lt_trans c.ha c.ha'
  have bK := Nat.pow_pos (n:=k) hB
  have hs := Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hB) c.hS
  rw [Nat.add_mul,Nat.add_assoc] at hs
  obtain ⟨z,hz⟩ := (Nat.dvd_add_iff_left (Nat.dvd_refl _)).mpr hs
  have hz0 : 0 < z := by
    have he := Nat.mul_pos (Nat.mul_pos c.ha (Nat.pow_pos (n:=d) hB)) bK
    rw [hz] at he
    by_cases h : z=0
    · simp [h] at he
    · omega
  have eq : a*B^d*B^k = b*z*B^k + z*y := by
    rw [hz,Nat.add_mul,Nat.mul_comm y z]; ac_rfl
  have lt : b*z < a*B^d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B^k)
    have hp := Nat.mul_pos hz0 c.hy
    omega
  obtain ⟨h,eh⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have hyz : z*y=h*B^k := by
    rw [eh,Nat.add_mul] at eq
    omega
  have hlt : h < z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B^k)
    rw [← hyz]
    exact Nat.mul_lt_mul_of_pos_left c.hy' hz0
  refine ⟨z,h,by omega,hlt,eh,hyz,?_⟩
  have hp := c.hP
  rw [Nat.add_mul] at hp
  have hy : a*B^d+b ∣ y*B^t :=
    (Nat.dvd_add_iff_right (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))).mpr hp
  rw [Nat.pow_add,← Nat.mul_assoc,← hyz,Nat.mul_assoc]
  exact Nat.dvd_trans hy (Nat.dvd_mul_left _ _)

/-- If B^s divides u*v without B dividing v, the multiplier u must be large. -/
theorem amplification {B s u v : Nat} (hu : 0 < u) (hv : ¬ B ∣ v)
    (hs : B^s ∣ u*v) : 2^s ≤ u := by
  cases s with
  | zero => exact hu
  | succ s =>
    by_cases e : u < 2^(s+1)
    · exfalso
      obtain ⟨x,hx⟩ := hs
      have hd : u ∣ x*B^(s+1) := by rw [Nat.mul_comm,← hx]; exact Nat.dvd_mul_right _ _
      obtain ⟨r,hr⟩ := BaseCount.squeeze hu e hd
      apply hv
      refine ⟨r,Nat.mul_left_cancel hu ?_⟩
      calc
        u*v = B^(s+1)*x := hx
        _ = (x*B^s)*B := by rw [Nat.pow_succ]; ac_rfl
        _ = u*(B*r) := by rw [hr]; ac_rfl
    · omega

/-- Strip powers of B from a quotient without dividing the prefix itself. -/
theorem reducedQuotient {B P h j : Nat} (hB : 0 < B) (hh : 0 < h) (hp : h < P)
    (hd : P ∣ h*B^j) : ∃ i v, P*v = h*B^i ∧ ¬ B ∣ v := by
  induction j with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at hd
    have hle := Nat.le_of_dvd hh hd
    omega
  | succ j ih =>
    obtain ⟨v,hv⟩ := hd
    by_cases e : B ∣ v
    · obtain ⟨w,rfl⟩ := e
      apply ih
      refine ⟨w,Nat.mul_right_cancel hB ?_⟩
      rw [Nat.pow_succ,← Nat.mul_assoc] at hv
      rw [hv]
      ac_rfl
    · exact ⟨j+1,v,hv.symm,e⟩

/-- A prefix ending in b must absorb more than d trailing base factors. -/
theorem firstGap {B a b d h j : Nat}
    (hB : 0 < B) (hb : 0 < b) (hh : 0 < h)
    (hh' : h < a*B^d) (hsmall : b*h < a*B^d) (hd : a*B^d+b ∣ h*B^j) : 2^d ≤ b := by
  obtain ⟨i,v,he,hv⟩ := reducedQuotient hB hh (Nat.lt_trans hh' (Nat.lt_add_of_pos_right hb)) hd
  have vpos : 0 < v := by
    by_cases h0 : v=0
    · exact False.elim (hv ⟨0,by simp [h0]⟩)
    · omega
  rw [Nat.add_mul] at he
  have hsm : b*v < B^i := by
    by_cases hm : B^i ≤ b*v
    · have h1 := Nat.mul_le_mul_left h hm
      have h2 := Nat.mul_lt_mul_of_pos_right hsmall vpos
      have h3 : h*(b*v) = b*h*v := by ac_rfl
      omega
    · omega
  have hvd : ∀ r, r ≤ i → r ≤ d → B^r ∣ b*v := by
    intro r hi hr
    have h1 : B^r ∣ a*B^d*v :=
      Nat.dvd_trans (Nat.pow_dvd_pow _ hr) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    apply (Nat.dvd_add_iff_right h1).mpr
    rw [he]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ hi) (Nat.dvd_mul_left _ _)
  have id : d < i := by
    by_cases hi : i ≤ d
    · have hj := Nat.le_of_dvd (Nat.mul_pos hb vpos) (hvd i (by omega) hi)
      omega
    · omega
  exact amplification hb hv (hvd d (by omega) (by omega))

theorem bothGaps {B a b d k y t : Nat} (c : Cut B a b d k y t) :
    2^d ≤ b ∧ 2^(d+k) < a*B^d := by
  obtain ⟨z,h,hh,hhz,he,hy,hdiv⟩ := isolate c
  have hB := Nat.lt_trans c.ha c.ha'
  have bpos := Nat.mul_pos c.hb (Nat.lt_trans hh hhz)
  have bh := Nat.mul_lt_mul_of_pos_left hhz c.hb
  have hd := firstGap hB c.hb hh (by omega : h < a*B^d) (by omega) hdiv
  have hk : 2^k ≤ z := by
    apply amplification (Nat.lt_trans hh hhz) (v:=y)
    · intro e
      rw [Nat.dvd_iff_mod_eq_zero] at e
      exact c.hz e
    · rw [hy]; exact Nat.dvd_mul_left _ _
  refine ⟨hd,?_⟩
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hd hk) (by omega)

theorem gapLength {B a b d k y t m : Nat} (c : Cut B a b d k y t)
    (hm : B ≤ 2^m) : 1+d+k ≤ m*m := by
  obtain ⟨hd,hdk⟩ := bothGaps c
  have hdm : d < m := by
    by_cases e : m ≤ d
    · have h := Nat.pow_le_pow_right (by decide : 0<2) e
      have b := c.hb'
      omega
    · omega
  have bp := Nat.lt_trans c.ha c.ha'
  have h1 := Nat.mul_lt_mul_of_pos_right c.ha' (Nat.pow_pos (n:=d) bp)
  have h2 : B*B^d ≤ 2^(m*m) := by
    rw [Nat.mul_comm,← Nat.pow_succ,Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_right (Nat.two_pow_pos m) hdm)
  by_cases e : m*m ≤ d+k
  · have h := Nat.pow_le_pow_right (by decide : 0<2) e
    omega
  · omega

/-- The final nonzero digit occurs in the first m^2 positions, counting from 1. -/
theorem coreBound {B m : Nat} {w : List Nat} (hm : B ≤ 2^m)
    (hc : canonical B w) (hg : edges B w) (h3 : 2 < weight w) :
    ∃ v c t, w = (v ++ [c]) ++ zeros t ∧ 0 < c ∧ (v ++ [c]).length ≤ m*m := by
  obtain ⟨a,b,d,k,y,t,cut,hl,v,c,he,hc⟩ := cutOfEdges hc hg h3
  have hw := gapLength cut hm
  refine ⟨v,c,t,he,hc,?_⟩
  rw [he,List.length_append,lenZero] at hl
  omega

end A383592.Bounds

/-!
Adding zeros preserves substring divisibility. For a fixed initial word,
the predicate eventually stabilizes, at an explicit exponent.
-/
namespace A383592.Padding
open DigitFactors
set_option maxHeartbeats 1300000

theorem zeroSucc (t : Nat) : zeros (t+1) = zeros t ++ [0] := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (List.cons 0) ih

theorem readPadding (B : Nat) (v : List Nat) (t : Nat) :
    DigitFactors.read B (v ++ zeros t) = DigitFactors.read B v * B^t := by
  rw [readAppend,readZero,lenZero,Nat.add_zero]

/-- Two prefixes of the same word are comparable by extension. -/
private theorem overlap {v x w y : List Nat} (h : v ++ x = w ++ y) :
    (∃ z, v = w ++ z ∧ y = z ++ x) ∨ (∃ z, w = v ++ z ∧ x = z ++ y) := by
  induction v generalizing w with
  | nil => exact Or.inr ⟨w,rfl,h⟩
  | cons a v ih =>
    cases w with
    | nil => exact Or.inl ⟨a::v,rfl,h.symm⟩
    | cons b w =>
      rw [List.cons_append,List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,ht⟩ := h
      rcases ih ht with ⟨z,h1,h2⟩|⟨z,h1,h2⟩
      · exact Or.inl ⟨z,congrArg (List.cons a) h1,h2⟩
      · exact Or.inr ⟨z,congrArg (List.cons a) h1,h2⟩

private theorem allZero {s : List Nat} (hs : weight s = 0) (B : Nat) :
    DigitFactors.read B s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [weight] at hs
    by_cases h : a=0
    · simp [DigitFactors.read,h,ih (by omega)]
    · rw [if_neg h] at hs
      omega

/-- Only factors in the initial word and suffixes of that word need testing. -/
private theorem sufficient {B t : Nat} {v : List Nat}
    (hi : ∀ l s r : List Nat, v = l ++ s ++ r → 0 < DigitFactors.read B s →
      DigitFactors.read B s ∣ DigitFactors.read B v * B^t)
    (he : ∀ l s : List Nat, v = l ++ s → 0 < DigitFactors.read B s →
      DigitFactors.read B s ∣ DigitFactors.read B v) :
    good B (v ++ zeros t) := by
  intro l s r e hp
  rw [readPadding]
  rcases overlap e with ⟨z,hz,_⟩|⟨x,hx,ht⟩
  · exact hi l s z hz hp
  have hlen := congrArg List.length ht
  have hwt := congrArg weight ht
  rw [lenZero,List.length_append] at hlen
  rw [wtZero,wtAppend] at hwt
  rcases overlap hx with ⟨y,_,hy⟩|⟨y,hy,hs⟩
  · rw [hy,wtAppend] at hwt
    rw [allZero (s:=s) (by omega) B] at hp
    contradiction
  · rw [hs,readAppend,allZero (s:=x) (by omega) B,Nat.add_zero] at hp ⊢
    have hp' : 0 < DigitFactors.read B y := by
      by_cases hf : DigitFactors.read B y = 0
      · simp [hf] at hp
      · omega
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right (he l y hy hp') _)
      (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega)))

theorem goodAppendZeros {B : Nat} {w : List Nat} (h : good B w) (t : Nat) :
    good B (w ++ zeros t) := by
  refine sufficient ?_ ?_
  · intro l s r e hp
    exact Nat.dvd_trans (h l s r e hp) (Nat.dvd_mul_right _ _)
  · intro l s e hp
    exact h l s [] (by simpa using e) hp

theorem goodAppendZero {B : Nat} {w : List Nat} (h : good B w) :
    good B (w ++ [0]) := goodAppendZeros h 1

theorem paddedIff {B t : Nat} {v : List Nat} (hB : 0 < B) :
    good B (v ++ zeros t) ↔
    (∀ l s r : List Nat, v = l ++ s ++ r → 0 < DigitFactors.read B s →
      DigitFactors.read B s ∣ DigitFactors.read B v * B^t) ∧
    (∀ l s : List Nat, v = l ++ s → 0 < DigitFactors.read B s →
      DigitFactors.read B s ∣ DigitFactors.read B v) := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => sufficient h.1 h.2⟩
  · intro l s r e hp
    rw [← readPadding]
    exact h l s (r ++ zeros t) (by rw [e,List.append_assoc (l ++ s)]) hp
  · intro l s e hp
    have hm := h l (s ++ zeros t) [] (by rw [e,List.append_nil,List.append_assoc])
    rw [readPadding,readPadding] at hm
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hB)
      (hm (Nat.mul_pos hp (Nat.pow_pos hB)))

/-- Any number of padding zeros can be reduced to t, once t ≥ M.
The inequality bounds every initial-word substring, not the padded length. -/
theorem shorten {B t M j : Nat} {v : List Nat} (hB : 2 ≤ B) (hv : digits B v)
    (hm : B^v.length < 2^(M+1)) (ht : M ≤ t) (h : good B (v ++ zeros j)) :
    good B (v ++ zeros t) := by
  have hp : 0 < B := by omega
  obtain ⟨hi,he⟩ := (paddedIff hp).mp h
  refine sufficient ?_ he
  intro l s r e hs
  have hd : digits B s := by
    rw [e] at hv
    exact (digitsSplit (digitsSplit hv).1).2
  have hl : s.length ≤ v.length := by
    rw [e,List.length_append,List.length_append]
    omega
  have hb := Nat.lt_trans (Nat.lt_of_lt_of_le (small hd) (Nat.pow_le_pow_right hp hl)) hm
  have hc := BaseCount.squeeze hs hb (hi l s r e hs)
  exact Nat.dvd_trans hc (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ht))

theorem goodRemoveZero {B t M : Nat} {v : List Nat} (hB : 2 ≤ B) (hv : digits B v)
    (hm : B^v.length < 2^(M+1)) (ht : M ≤ t) (h : good B ((v ++ zeros t) ++ [0])) :
    good B (v ++ zeros t) := by
  rw [List.append_assoc,← zeroSucc] at h
  exact shorten hB hv hm ht h

theorem stable {B t M j : Nat} {v : List Nat} (hB : 2 ≤ B) (hv : digits B v)
    (hm : B^v.length < 2^(M+1)) (ht : M ≤ t) (hj : M ≤ j) :
    good B (v ++ zeros t) ↔ good B (v ++ zeros j) :=
  ⟨shorten hB hv hm hj,shorten hB hv hm ht⟩

end A383592.Padding

/-!
A computable check against the original substring definition, and duplicate-free
finite lists for counting the exceptional words with at least three nonzero digits.
-/
namespace Enumeration
variable {α : Type}

/-- A point in a list splits it into a left and a right part. -/
theorem splitAtMem {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ l r, xs = l ++ x :: r := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with hx|hx
    · exact ⟨[],xs,by rw [hx]; rfl⟩
    · obtain ⟨l,r,he⟩ := ih hx
      exact ⟨a::l,r,congrArg (List.cons a) he⟩

theorem lengthSubset {p q : List α} (hp : distinct p)
    (hs : ∀ x, x ∈ p → x ∈ q) : p.length ≤ q.length := by
  induction p generalizing q with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    obtain ⟨hn,hp⟩ := distinctCons.mp hp
    obtain ⟨l,r,rfl⟩ := splitAtMem (hs a (by simp))
    have h : ∀ x, x ∈ p → x ∈ l ++ r := by
      intro x hx
      have he := hs x (by simp [hx])
      rw [memAppend,List.mem_cons] at he
      rw [memAppend]
      rcases he with h|e|h
      · exact Or.inl h
      · exact False.elim (hn (e ▸ hx))
      · exact Or.inr h
    have he := ih hp h
    rw [List.length_append] at he
    rw [List.length_append,List.length_cons,List.length_cons]
    omega

theorem equalLengths {p q : List α} (hp : distinct p) (hq : distinct q)
    (hs : ∀ x, x ∈ p ↔ x ∈ q) : p.length = q.length :=
  Nat.le_antisymm (lengthSubset hp (fun x => (hs x).mp))
    (lengthSubset hq (fun x => (hs x).mpr))

theorem uniqueSize {P : α → Prop} {m n : Nat}
    (hm : hasSize P m) (hn : hasSize P n) : m=n := by
  obtain ⟨p,hp,he,rfl⟩ := hm
  obtain ⟨q,hq,hf,rfl⟩ := hn
  exact equalLengths hp hq (fun x => (he x).trans (hf x).symm)

def keep (f : α → Bool) : List α → List α
  | [] => []
  | x::xs => if f x then x :: keep f xs else keep f xs

theorem memKeep {x : α} {xs : List α} {f : α → Bool} :
    x ∈ keep f xs ↔ x ∈ xs ∧ f x = true := by
  induction xs with
  | nil => simp [keep]
  | cons a xs ih =>
    rw [keep,List.mem_cons]
    split
    · rename_i ha
      rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨h,h'⟩)
        · exact ⟨Or.inl rfl,ha⟩
        · exact ⟨Or.inr h,h'⟩
      · rintro ⟨h|h,h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h,h'⟩
    · rename_i ha
      rw [ih]
      constructor
      · exact fun h => ⟨Or.inr h.1,h.2⟩
      · rintro ⟨h|h,h'⟩
        · exact False.elim (ha (h ▸ h'))
        · exact ⟨h,h'⟩

theorem distinctKeep {xs : List α} {f : α → Bool} (h : distinct xs) :
    distinct (keep f xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hn,h⟩ := distinctCons.mp h
    rw [keep]
    split
    · exact .cons (fun e => hn (memKeep.mp e).1) (ih h)
    · exact ih h
end Enumeration

namespace A383592.FiniteWords
open DigitFactors Enumeration
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def initial : List Nat → List (List Nat)
  | [] => [[]]
  | a::w => [] :: (initial w).map (List.cons a)

def factors : List Nat → List (List Nat)
  | [] => [[]]
  | a::w => initial (a::w) ++ factors w

theorem memInitial {s w : List Nat} : s ∈ initial w ↔ ∃ r, w=s++r := by
  induction w generalizing s with
  | nil =>
    cases s <;> simp [initial]
  | cons a w ih =>
    rw [initial,List.mem_cons,List.mem_map]
    constructor
    · rintro (rfl|⟨v,hv,rfl⟩)
      · exact ⟨_,rfl⟩
      obtain ⟨r,he⟩ := ih.mp hv
      exact ⟨r,congrArg (List.cons a) he⟩
    · rintro ⟨r,e⟩
      cases s with
      | nil => exact Or.inl rfl
      | cons b s =>
        rw [List.cons_append,List.cons.injEq] at e
        exact Or.inr ⟨s,ih.mpr ⟨r,e.2⟩,congrArg (fun c => c::s) e.1⟩

theorem memFactors {s w : List Nat} : s ∈ factors w ↔ ∃ l r, w=l++s++r := by
  induction w with
  | nil =>
    constructor
    · intro h
      have e : s = [] := by simpa [factors] using h
      exact ⟨[],[],by rw [e];rfl⟩
    · rintro ⟨l,r,h⟩
      have he := congrArg List.length h
      simp only [List.length_append,List.length_nil] at he
      have hz : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hz,factors]
  | cons a w ih =>
    rw [factors,memAppend,memInitial,ih]
    constructor
    · rintro (⟨r,hr⟩|⟨l,r,he⟩)
      · exact ⟨[],r,hr⟩
      · exact ⟨a::l,r,congrArg (List.cons a) he⟩
    · rintro ⟨l,r,e⟩
      cases l with
      | nil => exact Or.inl ⟨r,e⟩
      | cons b l =>
        rw [List.cons_append,List.cons_append,List.cons.injEq] at e
        exact Or.inr ⟨l,r,e.2⟩

def checkWord (B : Nat) (w : List Nat) : Bool :=
  (factors w).all (fun s => decide (0 < DigitFactors.read B s →
     DigitFactors.read B s ∣ DigitFactors.read B w))

theorem checkWordIff {B : Nat} {w : List Nat} :
    checkWord B w = true ↔ good B w := by
  rw [checkWord,List.all_eq_true]
  constructor
  · intro h l s r e
    exact of_decide_eq_true (h s (memFactors.mpr ⟨l,r,e⟩))
  · intro h s hs
    obtain ⟨l,r,he⟩ := memFactors.mp hs
    exact decide_eq_true (h l s r he)

def begins : List Nat → Bool
  | [] => false
  | a::_ => decide (0 < a)

theorem beginsIff {w : List Nat} :
    begins w = true ↔ ∃ a t, w=a::t ∧ 0<a := by
  cases w with
  | nil => simp [begins]
  | cons a w =>
    rw [begins,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨a,w,rfl,h⟩
    · rintro ⟨b,t,e,h⟩
      exact (List.cons.inj e).1.symm ▸ h

def allWords (B : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => blocks B (fun i => (allWords B n).map (List.cons (i-1)))

theorem allDistinct (B n : Nat) : distinct (allWords B n) := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [allWords]
    apply distinctBlocks
    · intro i _ _
      apply distinctMap ih
      intro a _ b _ h
      exact (List.cons.inj h).2
    · intro i j hi hj _ w h h'
      obtain ⟨x,_,hx⟩ := List.mem_map.mp h
      obtain ⟨y,_,hy⟩ := List.mem_map.mp h'
      have e := (List.cons.inj (hx.trans hy.symm)).1
      omega

theorem memAll {w : List Nat} {B n : Nat} :
    w ∈ allWords B n ↔ digits B w ∧ w.length=n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [allWords,digits]
  | succ n ih =>
    rw [allWords,memBlocks]
    constructor
    · rintro ⟨i,hi,hi',h⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨hd,hl⟩ := ih.mp hv
      refine ⟨?_,by rw [List.length_cons,hl]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h1
      · omega
      · exact hd _ h1
    · rintro ⟨hd,hl⟩
      cases w with
      | nil => simp at hl
      | cons a w =>
        obtain ⟨ha,hw⟩ := digitsCons hd
        exact ⟨a+1,by omega,ha,List.mem_map.mpr ⟨w,ih.mpr ⟨hw,by simpa using hl⟩,rfl⟩⟩

def exceptions (B n : Nat) : List (List Nat) :=
  keep (fun w => begins w && checkWord B w && decide (2<weight w)) (allWords B n)

theorem memExceptions {B n : Nat} {w : List Nat} :
    w ∈ exceptions B n ↔ canonical B w ∧ w.length=n ∧ good B w ∧ 2 < weight w := by
  simp only [exceptions,memKeep,memAll,Bool.and_eq_true,beginsIff,checkWordIff,decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1.1⟩,h.1.2,h.2.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2.1⟩,h.2.2.2⟩⟩

theorem excDistinct (B n : Nat) : distinct (exceptions B n) :=
  distinctKeep (allDistinct _ _)

theorem sixExample :
    canonical 6 [5,2,3,0,0,0,0,0] ∧ weight [5,2,3,0,0,0,0,0] = 3 ∧
    good 6 [5,2,3,0,0,0,0,0] ∧ ¬good 6 [5,2,3,0,0,0,0] := by
  refine ⟨⟨?_,5,_,rfl,by decide⟩,by decide,checkWordIff.mp (by decide),?_⟩
  · simp [digits]
  · rw [← checkWordIff]
    decide

end A383592.FiniteWords

/-!
The eventual counting theorem in every base B ≥ 2.
If B ≤ 2^m the exceptional families are constant in size by m^2 + m^3.
The ordinary one- and two-digit families supply the full two-step increment.
-/
namespace A383592.AllBases
open DigitFactors Enumeration A383592.FiniteWords
set_option maxHeartbeats 1900000

def threshold (m : Nat) := m*m + m*(m*m)

theorem lengthEstimate {B m : Nat} {v : List Nat} (hm : B ≤ 2^m)
    (hl : v.length ≤ m*m) : B^v.length < 2^(m*(m*m)+1) := by
  have hv := Nat.pow_le_pow_left hm v.length
  have hv' := Nat.pow_le_pow_right (Nat.two_pow_pos m) hl
  rw [← Nat.pow_mul 2 m (m*m)] at hv'
  exact Nat.lt_of_le_of_lt (Nat.le_trans hv hv')
    (Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_succ_self _))

theorem canonicalAdd {B : Nat} (hB : 0<B) {w : List Nat} (hc : canonical B w) :
    canonical B (w ++ [0]) := by
  obtain ⟨hd,a,v,rfl,ha⟩ := hc
  exact ⟨digitsJoin hd (by simpa [digits] using hB),a,v++[0],by simp,ha⟩

theorem canonicalDrop {B : Nat} {w : List Nat} (hc : canonical B (w ++ [0])) :
    canonical B w := by
  obtain ⟨hd,a,v,he,ha⟩ := hc
  refine ⟨(digitsSplit hd).1,?_⟩
  cases w with
  | nil =>
    have e : 0 = a := (List.cons.inj he).1
    omega
  | cons b w =>
    have e : b=a := (List.cons.inj he).1
    exact ⟨b,w,rfl,by omega⟩

theorem appendWeight (w : List Nat) : weight (w ++ [0]) = weight w := by
  simp [wtAppend,weight]

theorem extend {B n : Nat} (hB : 2 ≤ B) {w : List Nat} (h : w ∈ exceptions B n) :
    w ++ [0] ∈ exceptions B (n+1) := by
  obtain ⟨hc,hl,hg,hw⟩ := memExceptions.mp h
  exact memExceptions.mpr ⟨canonicalAdd (by omega) hc,by simp [hl],
    Padding.goodAppendZero hg,by rwa [appendWeight]⟩

/-- Above the threshold each exceptional word has a unique shorter predecessor. -/
theorem contract {B m n : Nat} (hB : 2 ≤ B) (hm : B ≤ 2^m) (hn : threshold m ≤ n)
    {w : List Nat} (h : w ∈ exceptions B (n+1)) :
    ∃ u, u ∈ exceptions B n ∧ u ++ [0] = w := by
  obtain ⟨hc,hl,hg,hw⟩ := memExceptions.mp h
  obtain ⟨v,c,t,he,_,hv⟩ := Bounds.coreBound hm hc (goodEdges hg) hw
  subst w
  have hd := (digitsSplit hc.1).1
  rw [List.length_append,lenZero] at hl
  unfold threshold at hn
  have hnon : m*m ≤ m*m + m*(m*m) := Nat.le_add_right _ _
  have hle := Nat.le_trans (Nat.le_trans hv hnon) hn
  obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
  rw [Padding.zeroSucc,← List.append_assoc] at hc hg hw ⊢
  refine ⟨(v++[c]) ++ zeros s,memExceptions.mpr ⟨canonicalDrop hc,?_,?_,?_⟩,rfl⟩
  · rw [List.length_append,lenZero]
    omega
  · exact Padding.goodRemoveZero hB hd (lengthEstimate hm hv) (by omega) hg
  · rwa [appendWeight] at hw

/-- Count of exceptional integers, with no assumptions about their existence. -/
def extra (B n : Nat) := (exceptions B n).length

theorem extraStep {B m : Nat} (hB : 2 ≤ B) (hm : B ≤ 2^m)
    (n : Nat) (hn : threshold m ≤ n) : extra B (n+1) = extra B n := by
  have hd : distinct ((exceptions B n).map (fun w => w ++ [0])) :=
    distinctMap (excDistinct B n) (fun _ _ _ _ h => List.append_cancel_right h)
  have eq := equalLengths (excDistinct B (n+1)) hd (by
    intro w
    rw [List.mem_map]
    constructor
    · exact contract hB hm hn
    · rintro ⟨v,hv,rfl⟩
      exact extend hB hv)
  rw [List.length_map] at eq
  exact eq

theorem extraStable {B m : Nat} (hB : 2 ≤ B) (hm : B ≤ 2^m)
    (n : Nat) (hn : threshold m ≤ n) : extra B n = extra B (threshold m) := by
  induction n using Nat.strongInductionOn with
  | _ n ih =>
    by_cases h : n=threshold m
    · rw [h]
    cases n with
    | zero => omega
    | succ n =>
      rw [extraStep hB hm n (by omega)]
      exact ih n (by omega) (by omega)

/-- One finite length decides whether any exceptional words exist in this base. -/
theorem finiteTest {B m : Nat} (hB : 2 ≤ B) (hm : B ≤ 2^m) :
    (∃ w, canonical B w ∧ good B w ∧ 2 < weight w) ↔ 0 < extra B (threshold m) := by
  constructor
  · rintro ⟨w,hc,hg,hw⟩
    have he : ∀ i, w.length ≤ i → 0 < extra B i := by
      intro i hi
      have hx : ∃ v, v ∈ exceptions B i := by
        induction i using Nat.strongInductionOn with
        | _ i ih =>
          by_cases h : w.length=i
          · exact ⟨w,memExceptions.mpr ⟨hc,h,hg,hw⟩⟩
          cases i with
          | zero => omega
          | succ i =>
            obtain ⟨v,hv⟩ := ih i (by omega) (by omega)
            exact ⟨_,extend hB hv⟩
      obtain ⟨v,hv⟩ := hx
      obtain ⟨l,r,e⟩ := splitAtMem hv
      rw [extra,e,List.length_append,List.length_cons]
      exact Nat.add_pos_right _ (Nat.succ_pos _)
    rw [← extraStable hB hm (threshold m+w.length) (by omega)]
    exact he _ (by omega)
  · intro h
    unfold extra at h
    have hx : ∃ w, w ∈ exceptions B (threshold m) := by
      cases he : exceptions B (threshold m) with
      | nil => rw [he] at h; contradiction
      | cons x xs => exact ⟨x,by simp⟩
    obtain ⟨w,hw⟩ := hx
    obtain ⟨hc,_,hg,hw⟩ := memExceptions.mp hw
    exact ⟨w,hc,hg,hw⟩

/-- Count of all solutions, partitioned by whether at most two digits are nonzero. -/
def total (B n : Nat) := BaseCardinality.count B n + extra B n

def memberAt (B n x : Nat) : Prop :=
  0 < x ∧ ∃ w, canonical B w ∧ w.length = n ∧ DigitFactors.read B w = x ∧
    everyExpansionDivides B x w

/-- The count includes each integer exactly once, with the literal substring test. -/
theorem totalCorrect {B : Nat} (hB : 2 ≤ B) (n : Nat) :
    hasSize (memberAt B n) (total B n) := by
  have bp : 0 < B := by omega
  let source := BaseCardinality.words B n ++ exceptions B n
  have hs : distinct source := by
    refine distinctAppend (BaseCardinality.distinctWords B n) (excDistinct B n) ?_
    intro x hx hy
    have lo := ((BaseCardinality.memWords bp).mp hx).2.2.2
    have hi := (memExceptions.mp hy).2.2.2
    omega
  have spec : ∀ w, w ∈ source ↔ canonical B w ∧ w.length=n ∧ good B w := by
    intro w
    dsimp only [source]
    rw [memAppend,BaseCardinality.memWords bp,memExceptions]
    constructor
    · rintro (⟨c,l,g,_⟩|⟨c,l,g,_⟩) <;> exact ⟨c,l,g⟩
    · rintro ⟨c,l,g⟩
      by_cases e : 2 < weight w
      · exact Or.inr ⟨c,l,g,e⟩
      · exact Or.inl ⟨c,l,g,by omega⟩
  refine ⟨source.map (DigitFactors.read B),?_,?_,?_⟩
  · exact distinctMap hs (fun u hu v hv he =>
      canonicalUnique bp ((spec u).mp hu).1 ((spec v).mp hv).1 he)
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hc,hl,hg⟩ := (spec _).mp hw
      exact ⟨readPositive hc,w,hc,hl,rfl,(literalIff hc.1 rfl).mpr hg⟩
    · rintro ⟨_,w,hc,hl,he,h⟩
      exact ⟨w,(spec _).mpr ⟨hc,hl,(literalIff hc.1 he).mp h⟩,he⟩
  · rw [List.length_map]
    dsimp only [source]
    rw [List.length_append,BaseCardinality.lenWords]
    rfl

theorem thresholdLarge {m : Nat} (hm : 0<m) : 3*m ≤ threshold m + 2 := by
  unfold threshold
  by_cases h : m=1
  · subst m; decide
  have h1 := Nat.mul_le_mul_right m (by omega : 2 ≤ m)
  have h2 := Nat.le_mul_of_pos_left (m*m) hm
  omega

/-- For every B, the eventual increment in two places is the sum of squares
of the class sizes of positive digits with equal B-free parts. -/
theorem totalStep {B m : Nat} (hB : 2 ≤ B) (hm : B ≤ 2^m)
    (n : Nat) (hn : threshold m ≤ n) :
    total B (n+2) = total B n + BaseCount.stepConstant B := by
  have mp : 0<m := by
    cases m with
    | zero => simp at hm; omega
    | succ _ => omega
  have hmax := Nat.le_trans hm (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ m))
  have hlen := thresholdLarge mp
  unfold total
  rw [BaseCardinality.countStep hB mp hmax n (by omega),
    extraStep hB hm (n+1) (by omega),extraStep hB hm n hn]
  omega

theorem totalSquares {B m : Nat} (hB : 2 ≤ B) (hm : B ≤ 2^m)
    (n : Nat) (hn : threshold m ≤ n) :
    total B (n+2) = total B n +
      BaseCount.sumPos (B-1) (fun r => (BaseCount.classSize B m r)^2) := by
  have mp : 0<m := by
    cases m with
    | zero => simp at hm; omega
    | succ _ => omega
  have hmax := Nat.le_trans hm (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ m))
  rw [totalStep hB hm n hn,BaseCount.constantEq hB mp hmax,BaseCount.sumSquares]

theorem eventual {B : Nat} (hB : 2 ≤ B) :
    ∃ N, ∀ n ≥ N, total B (n+2) = total B n + BaseCount.stepConstant B :=
  ⟨threshold (B+1),totalStep hB (BaseCount.digitCap B)⟩

/-- Independent bridge to the sharp decimal formula. -/
theorem specializes (n : Nat) : total 10 n = Parameters.count n :=
  uniqueSize (totalCorrect (by decide : 2 ≤ 10) n) (Cardinality.exactCount n)

end A383592.AllBases

namespace A383592.Families
open DigitFactors FiniteWords AllBases
set_option maxHeartbeats 1350000

private theorem suffixThree {l s : List Nat} {a b c : Nat} (h : [a,b,c] = l ++ s) :
    s = [a,b,c] ∨ s=[b,c] ∨ s=[c] ∨ s=[] := by
  cases l with
  | nil => exact Or.inl h.symm
  | cons x l =>
    have t := (List.cons.inj h).2
    cases l with
    | nil => exact Or.inr (Or.inl t.symm)
    | cons y l =>
      have u := (List.cons.inj t).2
      cases l with
      | nil => exact Or.inr (Or.inr (Or.inl u.symm))
      | cons z l =>
        have he : ([] : List Nat) = l ++ s := (List.cons.inj u).2
        have e := congrArg List.length he
        rw [List.length_nil,List.length_append] at e
        exact Or.inr (Or.inr (Or.inr (List.eq_nil_of_length_eq_zero (by omega))))

private theorem factorThree {l s r : List Nat} {a b c : Nat} (h : [a,b,c] = l ++ s ++ r) :
    s=[] ∨ s=[a] ∨ s=[a,b] ∨ s=[a,b,c] ∨ s=[b] ∨ s=[b,c] ∨ s=[c] := by
  have hl := memFactors.mpr (show ∃ l' r', [a,b,c] = l' ++ s ++ r' from ⟨l,r,h⟩)
  simp [factors,initial] at hl
  rcases hl with h|h|h|h|h|h|h|h|h|h <;> simp [h]

/-- A sufficient test for the explicit three-digit constructions below. -/
theorem triplePadding {B a b c t : Nat} (hB : 0<B)
    (ha : a ∣ DigitFactors.read B [a,b,c] * B^t)
    (hb : b ∣ DigitFactors.read B [a,b,c] * B^t)
    (hp : a*B+b ∣ DigitFactors.read B [a,b,c] * B^t)
    (hs : b*B+c ∣ DigitFactors.read B [a,b,c])
    (hc : c ∣ DigitFactors.read B [a,b,c]) :
    good B ([a,b,c] ++ zeros t) := by
  apply (Padding.paddedIff hB).mpr
  have hs' : DigitFactors.read B [b,c] ∣ DigitFactors.read B [a,b,c] := by
    simpa only [DigitFactors.read,List.length_cons,List.length_nil,Nat.pow_one,Nat.pow_zero,
      Nat.mul_one,Nat.add_zero] using hs
  have hc' : DigitFactors.read B [c] ∣ DigitFactors.read B [a,b,c] := by
    simpa only [DigitFactors.read,List.length_cons,List.length_nil,Nat.pow_one,Nat.pow_zero,
      Nat.mul_one,Nat.add_zero] using hc
  constructor
  · intro l s r e hn
    rcases factorThree e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [DigitFactors.read] at hn
    · simpa [DigitFactors.read] using ha
    · simpa [DigitFactors.read] using hp
    · exact Nat.dvd_mul_right _ _
    · simpa [DigitFactors.read] using hb
    · exact Nat.dvd_trans hs' (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans hc' (Nat.dvd_mul_right _ _)
  · intro l s e hn
    rcases suffixThree e with rfl|rfl|rfl|rfl
    · exact Nat.dvd_refl _
    · exact hs'
    · exact hc'
    · simp [DigitFactors.read] at hn

theorem repeated {B : Nat} {w : List Nat} (hp : 0<B) (h : canonical B w) (t : Nat) :
    canonical B (w ++ zeros t) := by
  induction t with
  | zero => simpa [zeros] using h
  | succ t ih =>
    rw [Padding.zeroSucc,← List.append_assoc]
    exact canonicalAdd hp ih

private theorem parameters (j : Nat) : 5 ∣ 16^j-1 ∧ j+1 ≤ 16^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨⟨r,he⟩,hl⟩ := ih
    rw [Nat.pow_succ]
    exact ⟨⟨16*r+3,by omega⟩,by omega⟩

/-- In each base 2*(16^j-1), j ≥ 1, digits 1,2,16^j-1 followed by 4j+1
zeros satisfy all positive substring divisibilities. -/
theorem family (j : Nat) (hj : 1 ≤ j) :
    let x := 16^j-1
    let B := 2*x
    let w := [1,2,x] ++ zeros (4*j+1)
    canonical B w ∧ good B w ∧ weight w=3 := by
  let x := 16^j-1
  let B := 2*x
  let t := 4*j+1
  have h16 : 16 ≤ 16^j := Nat.pow_le_pow_right (by decide : 0<16) hj
  have hx : 15 ≤ x := by dsimp [x]; omega
  have bp : 0<B := by dsimp [B]; omega
  have h5 : 5 ∣ x := (parameters j).1
  have e : B+2 = 2^t := by
    dsimp [t,B,x]
    rw [Nat.pow_succ,Nat.pow_mul,show 2^4=16 by decide]
    omega
  have hd : B+2 ∣ B^t := by
    rw [e]
    exact ⟨x^t, Nat.mul_pow _ _ _⟩
  have es : 2*B+x = 5*x := by dsimp [B]; omega
  have hs : 2*B+x ∣ DigitFactors.read B [1,2,x] := by
    have er : DigitFactors.read B [1,2,x] = B*B+(2*B+x) := by simp [DigitFactors.read,Nat.pow_two]
    rw [er]
    apply (Nat.dvd_add_iff_left (Nat.dvd_refl _)).mp
    rw [es]
    have h1 : 5 ∣ B := Nat.dvd_trans h5 (Nat.dvd_mul_left x 2)
    exact Nat.mul_dvd_mul h1 (Nat.dvd_mul_left x 2)
  have hc : x ∣ DigitFactors.read B [1,2,x] :=
    Nat.dvd_trans (by rw [es];exact Nat.dvd_mul_left _ _) hs
  have hb : 2 ∣ B^t := by
    have ht : 1 ≤ t := by dsimp [t];omega
    exact Nat.dvd_trans (Nat.dvd_mul_right 2 x)
      (by simpa using Nat.pow_dvd_pow B ht)
  change canonical B ([1,2,x] ++ zeros t) ∧ good B ([1,2,x] ++ zeros t) ∧
    weight ([1,2,x] ++ zeros t)=3
  refine ⟨repeated bp ?_ t,?_,?_⟩
  · refine ⟨?_,1,[2,x],rfl,by decide⟩
    intro y hy
    simp at hy
    dsimp [B]
    omega
  · apply triplePadding bp (Nat.one_dvd _) (Nat.dvd_trans hb (Nat.dvd_mul_left _ _)) _ hs hc
    rw [Nat.one_mul]
    exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
  · simp [wtAppend,weight,show x≠0 by omega]

/-- In particular the exception phenomenon occurs in unboundedly many bases. -/
theorem unbounded (L : Nat) :
    ∃ B, L < B ∧ ∃ w, canonical B w ∧ good B w ∧ weight w=3 := by
  have h := (parameters (L+1)).2
  exact ⟨2*(16^(L+1)-1),by omega,_,family (L+1) (by omega)⟩

end A383592.Families

/-!
A prime-power base admits no word with three positive digits.  The key
step is the linear ordering of divisors of a power of the base.
-/
namespace A383592.PrimePower
open DigitFactors A383592.BaseCount
set_option maxHeartbeats 1100000

/-- Primality via the elementary positive-divisor definition. -/
def isPrime (p : Nat) := 2 ≤ p ∧ ∀ u, u ∣ p → u = 1 ∨ u = p

def isPrimePower (B : Nat) := ∃ p r : Nat, isPrime p ∧ 0 < r ∧ B = p^r

private theorem cancel {x y z : Nat}
    (h : x.gcd y = 1) (hd : x ∣ z*y) : x ∣ z := by
  have g := Nat.dvd_gcd (Nat.dvd_mul_left x z) hd
  rwa [Nat.gcd_mul_left, h, Nat.mul_one] at g

private theorem divisor {p : Nat} (hp : isPrime p) (n : Nat) {u : Nat}
    (hu : u ∣ p^n) : ∃ i, u=p^i := by
  induction n generalizing u with
  | zero =>
    exact ⟨0,Nat.eq_one_of_dvd_one hu⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hu
    rcases hp.2 _ (Nat.gcd_dvd_right u p) with hc|hc
    · exact ih (cancel hc hu)
    · have hd : p ∣ u := by
        have h := Nat.gcd_dvd_left u p
        rwa [hc] at h
      obtain ⟨v,rfl⟩ := hd
      have hl := hp.1
      rw [Nat.mul_comm p v] at hu
      obtain ⟨i,rfl⟩ := ih (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p) hu)
      exact ⟨i+1,by rw [Nat.pow_succ,Nat.mul_comm]⟩

theorem comparable {B u n : Nat} (hB : isPrimePower B) (hu : u ∣ B^n) :
    u ∣ B ∨ B ∣ u := by
  obtain ⟨p,r,hp,_,rfl⟩ := hB
  rw [← Nat.pow_mul] at hu
  obtain ⟨i,rfl⟩ := divisor hp _ hu
  by_cases h : i ≤ r
  · exact Or.inl (Nat.pow_dvd_pow p h)
  · exact Or.inr (Nat.pow_dvd_pow p (by omega))

/-- For P = a B^d + b, no larger base factor of P can appear at a higher power. -/
theorem gcdBound {B b d : Nat} (hB : isPrimePower B) (hb : 0 < b)
    (hb' : b < B) (hd : 0 < d) (a j : Nat) :
    Nat.gcd (a*B^d + b) (B^j) ≤ b := by
  have hl : B ∣ a*B^d := by
    have h : B ∣ B^d := by simpa using (Nat.pow_dvd_pow B (show 1 ≤ d from hd))
    exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)
  have hg := Nat.gcd_dvd_left (a*B^d+b) (B^j)
  rcases comparable hB (Nat.gcd_dvd_right (a*B^d+b) (B^j)) with h|h
  · exact Nat.le_of_dvd hb ((Nat.dvd_add_iff_right (Nat.dvd_trans h hl)).mpr hg)
  · have he := Nat.le_of_dvd hb ((Nat.dvd_add_iff_right hl).mpr (Nat.dvd_trans h hg))
    omega

theorem impossible {B a b d k y t : Nat} (hB : isPrimePower B)
    (c : Cut B a b d k y t) : False := by
  obtain ⟨z,h,hh,hz,ha,_,hd⟩ := Bounds.isolate c
  let P := a*B^d+b
  have hpp : 0 < P := Nat.add_pos_right _ c.hb
  have hold := Nat.dvd_gcd (Nat.dvd_mul_left P h) hd
  rw [Nat.gcd_mul_left] at hold
  have le := Nat.le_of_dvd (Nat.mul_pos hh (Nat.gcd_pos_of_pos_left _ hpp)) hold
  have bound := Nat.mul_le_mul_left h (gcdBound hB c.hb c.hb' c.hd a (k+t))
  have less := Nat.mul_lt_mul_of_pos_left hz c.hb
  rw [Nat.mul_comm b h] at less
  dsimp only [P] at le
  omega

private theorem coprime {B a : Nat} (hp : isPrime B) (ha : 0 < a) (ha' : a < B) :
    a.gcd B = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_right a B) with h|h
  · exact h
  · have he := Nat.le_of_dvd ha (Nat.gcd_dvd_left a B)
    omega

private theorem cancelDigit {B a x i : Nat} (hp : isPrime B) (ha : 0 < a)
    (ha' : a < B) (h : a ∣ x*B^i) : a ∣ x := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    exact ih (cancel (coprime hp ha ha') h)

theorem primeQualified {B a b d t : Nat} (hp : isPrime B) (ha : 0 < a)
    (ha' : a < B) (hb : 0 < b) (hb' : b < B) (hd : 0 < d) :
    qualified B a b d t ↔ a = b ∧ d ≤ t+1 := by
  have hB : 0 < B := by omega
  constructor
  · intro h
    have ht := tailBound ha hb hb' h
    obtain ⟨h1,h2⟩ := (normalized hB hd ht).mp h
    exact ⟨Nat.dvd_antisymm (cancelDigit hp ha ha' h2) (cancelDigit hp hb hb' h1),ht⟩
  · rintro ⟨rfl,ht⟩
    exact (normalized hB hd ht).mpr ⟨Nat.dvd_mul_right _ _,Nat.dvd_mul_right _ _⟩

private theorem diagonalSum {n a : Nat} (ha : 0 < a) (hle : a ≤ n) :
    sumPos n (fun b => if a=b then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumPos]
    by_cases h : a = n+1
    · have hz : sumPos n (fun b => if a=b then 1 else 0) = sumPos n (fun _ => 0) := by
        apply sumCongr
        intro i _ hi
        rw [if_neg (by omega)]
      rw [hz,sumZero,if_pos h]
    · rw [if_neg h,ih (by omega)]

theorem primePair {B d t : Nat} (hp : isPrime B) (hd : 0 < d) :
    pairCount B d t = if d ≤ t+1 then B-1 else 0 := by
  have hB := hp.1
  split
  next ht =>
    rw [← BaseCardinality.sumOnes (B-1)]
    apply sumCongr
    intro a ha ha'
    apply Eq.trans _ (diagonalSum ha ha')
    apply sumCongr
    intro b hb hb'
    simp only [primeQualified hp ha (by omega) hb (by omega) hd,ht,and_true]
  next ht => exact pairZero (by omega)

private theorem sumUpTo (n k v : Nat) :
    sumPos n (fun i => if i ≤ k then v else 0) = min n k * v := by
  induction n with
  | zero => simp [sumPos]
  | succ n ih =>
    rw [sumPos,ih]
    by_cases h : n+1 ≤ k
    · rw [if_pos h,Nat.min_eq_left h,Nat.min_eq_left (by omega : n ≤ k),Nat.succ_mul]
    · rw [if_neg h,Nat.min_eq_right (by omega : k ≤ n+1),Nat.min_eq_right (by omega : k ≤ n),Nat.add_zero]

theorem primeTwoCount {B : Nat} (hp : isPrime B) (n : Nat) :
    twoCount B n = (n/2)*(B-1) := by
  have he : twoCount B n = sumPos (n-1) (fun d => if d ≤ n/2 then B-1 else 0) := by
    apply sumCongr
    intro d hd dh
    rw [primePair hp hd]
    split <;> split <;> omega
  rw [he,sumUpTo,Nat.min_eq_right (by omega : n/2 ≤ n-1)]

theorem primeCount {B : Nat} (hp : isPrime B) {n : Nat} (hn : 0 < n) :
    BaseCardinality.count B n = (n/2+1)*(B-1) := by
  rw [BaseCardinality.count,if_neg (by omega : n ≠ 0),primeTwoCount hp,Nat.succ_mul,Nat.add_comm]

theorem atLeastTwo {B : Nat} (hB : isPrimePower B) : 2 ≤ B := by
  obtain ⟨p,r,hp,hr,rfl⟩ := hB
  have h := hp.1
  have he := Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ r from hr)
  rw [Nat.pow_one] at he
  omega

theorem primeIsPower {B : Nat} (hp : isPrime B) : isPrimePower B :=
  ⟨B,1,hp,by decide,(Nat.pow_one B).symm⟩

theorem edgeWeight {B : Nat} (hB : isPrimePower B) (w : List Nat)
    (hc : canonical B w) (he : edges B w) : weight w = 1 ∨ weight w = 2 := by
  have hp : 0 < weight w := by
    obtain ⟨_,a,v,rfl,ha⟩ := hc
    rw [weight]
    split <;> omega
  by_cases hb : 2 < weight w
  · obtain ⟨a,b,d,k,y,t,h,_⟩ := cutOfEdges hc he hb
    exact False.elim (impossible hB h)
  · omega

theorem weightBound {B : Nat} (hB : isPrimePower B) {w : List Nat}
    (hc : canonical B w) (hg : good B w) : weight w ≤ 2 := by
  have hw := edgeWeight hB w hc (goodEdges hg)
  omega

theorem edgesQualified (B a b i t : Nat) (hB : 0 < B) (ha : 0<a) (hb : 0<b)
    (h : edges B (two a b i t)) : qualified B a b (i+1) t := by
  have h1 := h.1 (a :: zeros i) (b :: zeros t) rfl
  have h2 := h.2 a (zeros i ++ b :: zeros t) rfl
  rw [readAppend,readZero,Nat.zero_mul,Nat.zero_add] at h2
  rw [twoValue,DigitFactors.read,readZero,lenZero,Nat.add_zero] at h1 h2
  have h1' := h1 (Nat.mul_pos ha (Nat.pow_pos hB))
  have h2' := h2 (Nat.mul_pos hb (Nat.pow_pos hB))
  have hd := Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hB) h2'
  refine ⟨(Nat.dvd_add_iff_left (Nat.dvd_refl b)).mpr hd,?_⟩
  rw [value,Nat.add_mul] at h1'
  exact (Nat.dvd_add_iff_right (Nat.dvd_trans
    (Nat.mul_dvd_mul_left a (Nat.pow_dvd_pow B (Nat.le_succ i)))
    (Nat.dvd_mul_right _ _))).mpr h1'

private theorem zeroTail {s : List Nat} (h : weight s = 0) :
    s = zeros s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a = 0
    · subst a
      exact congrArg (List.cons 0) (ih (by simpa [weight] using h))
    · simp [weight,he] at h; omega

theorem goodIffEdges {B : Nat} (hB : isPrimePower B) (w : List Nat) (hc : canonical B w) :
    good B w ↔ edges B w := by
  refine ⟨goodEdges,?_⟩
  intro h
  have hw := edgeWeight hB w hc h
  apply (classify _ hc (by omega)).mpr
  obtain ⟨hd,a,v,rfl,ha⟩ := hc
  obtain ⟨ha',hv⟩ := digitsCons hd
  rw [weight, if_neg (Nat.ne_of_gt ha)] at hw
  rcases hw with h1|h2
  · exact Or.inl ⟨a,v.length,ha,ha',congrArg (List.cons a) (zeroTail (by omega))⟩
  obtain ⟨i,b,u,hv',hb⟩ := getSecond (w:=v) (by omega)
  subst v
  have hb' := (digitsCons (digitsSplit hv).2).1
  rw [wtAppend,wtZero,weight,if_neg (Nat.ne_of_gt hb)] at h2
  have he := zeroTail (s:=u) (by omega)
  refine Or.inr ⟨a,b,i,u.length,ha,ha',hb,hb',?_,?_⟩
  · exact congrArg (fun s => a :: (zeros i ++ b :: s)) he
  · apply edgesQualified B a b i u.length (by omega) ha hb
    exact (congrArg (fun s => edges B (a :: (zeros i ++ b :: s))) he).mp h

theorem powerClassify {B : Nat} (hB : isPrimePower B) (w : List Nat) (hc : canonical B w) :
    good B w ↔
    (∃ a t, 0 < a ∧ a < B ∧ w = a :: zeros t) ∨
    (∃ a b i t, 0 < a ∧ a < B ∧ 0 < b ∧ b < B ∧
       w = two a b i t ∧ qualified B a b (i+1) t) := by
  constructor
  · intro hg
    exact (classify w hc (weightBound hB hc hg)).mp hg
  · rintro (⟨a,t,_,_,rfl⟩|⟨a,b,i,t,ha,_,hb,_,rfl,h⟩)
    · exact goodOne B a t
    · exact (goodTwo B a b i t (by omega) ha hb).mpr h

open Enumeration

theorem exactWordCount {B : Nat} (hB : isPrimePower B) (n : Nat) :
    hasSize (fun w => canonical B w ∧ w.length = n ∧ good B w)
      (BaseCardinality.count B n) := by
  have h := atLeastTwo hB
  have hp : 0 < B := by omega
  refine ⟨BaseCardinality.words B n,BaseCardinality.distinctWords B n,?_,
    BaseCardinality.lenWords B n⟩
  intro w
  rw [BaseCardinality.memWords hp]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,
    fun h => ⟨h.1,h.2.1,h.2.2,weightBound hB h.1 h.2.2⟩⟩

/-- Literal membership using all substrings, without a weight assumption. -/
def memberAt (B n m : Nat) : Prop :=
  0 < m ∧ ∃ w, canonical B w ∧ w.length = n ∧ DigitFactors.read B w = m ∧
    everyExpansionDivides B m w

theorem exactCount {B : Nat} (hB : isPrimePower B) (n : Nat) :
    hasSize (memberAt B n) (BaseCardinality.count B n) := by
  have h := atLeastTwo hB
  obtain ⟨l,hl,hm,hc⟩ := BaseCardinality.exactCount (by omega : 0 < B) n
  refine ⟨l,hl,?_,hc⟩
  intro m
  rw [hm]
  constructor
  · rintro ⟨hp,w,hw,hlen,hv,he,_⟩
    exact ⟨hp,w,hw,hlen,hv,he⟩
  · rintro ⟨hp,w,hw,hlen,hv,he⟩
    exact ⟨hp,w,hw,hlen,hv,he,weightBound hB hw ((literalIff hw.1 hv).mp he)⟩

theorem primeExact {B : Nat} (hp : isPrime B) {n : Nat} (hn : 0 < n) :
    hasSize (memberAt B n) ((n/2+1)*(B-1)) := by
  rw [← primeCount hp hn]
  exact exactCount (primeIsPower hp) n

/-! ### Exact counts in every prime-power base -/

private theorem oneBase {B a : Nat} (hB : isPrimePower B) (ha : 0 < a) (ha' : a < B)
    (x i : Nat) (hi : 0 < i) : a ∣ x*B^i ↔ a ∣ x*B := by
  constructor
  · intro h
    have hg := Nat.dvd_gcd (Nat.dvd_mul_left a x) h
    rw [Nat.gcd_mul_left] at hg
    rcases comparable hB (Nat.gcd_dvd_right a (B^i)) with hc|hc
    · exact Nat.dvd_trans hg (Nat.mul_dvd_mul_left x hc)
    · have he := Nat.le_of_dvd ha (Nat.dvd_trans hc (Nat.gcd_dvd_left a (B^i)))
      omega
  · intro h
    have hpow : B ∣ B^i := by simpa using (Nat.pow_dvd_pow B (show 1 ≤ i from hi))
    exact Nat.dvd_trans h (Nat.mul_dvd_mul_left x hpow)

private theorem matchPair {B a b i j : Nat} (hB : isPrimePower B)
    (ha : 0 < a) (ha' : a < B) (hb : 0 < b) (hb' : b < B) (hi : 0 < i) (hj : 0 < j) :
    (b ∣ a*B^i ∧ a ∣ b*B^j) ↔ residue B B a = residue B B b := by
  have hm := digitCap B
  have hp : 0 < B := by omega
  rw [← sameResidue (B:=B) (m:=B) ha (by omega) hb (by omega),oneBase hB hb hb' a i hi,
      oneBase hB ha ha' b j hj,oneBase hB hb hb' a B hp,oneBase hB ha ha' b B hp]

/-- Once a full extra zero is present, only the residual parts matter. -/
theorem fullPowerPair {B d t : Nat} (hB : isPrimePower B) (hd : 0 < d) (ht : d ≤ t) :
    pairCount B d t = stepConstant B := by
  have h := atLeastTwo hB
  apply sumCongr
  intro a ha ha'
  apply sumCongr
  intro b hb hb'
  have he : qualified B a b d t ↔ residue B B a = residue B B b := by
    rw [normalized (by omega) hd (by omega)]
    exact matchPair hB ha (by omega) hb (by omega) hd (by omega)
  simp only [he]

private theorem matchOrdered {B a b : Nat} (hB : isPrimePower B)
    (he : residue B B a = residue B B b) : a ∣ b ∨ b ∣ a := by
  have hd : Nat.gcd a (B^B) ∣ Nat.gcd b (B^B) ∨
      Nat.gcd b (B^B) ∣ Nat.gcd a (B^B) := by
    obtain ⟨p,r,hp,_,rfl⟩ := hB
    have ha := Nat.gcd_dvd_right a ((p^r)^(p^r))
    have hb := Nat.gcd_dvd_right b ((p^r)^(p^r))
    rw [← Nat.pow_mul] at ha hb
    obtain ⟨i,hi⟩ := divisor hp _ ha
    obtain ⟨j,hj⟩ := divisor hp _ hb
    rw [← Nat.pow_mul,hi,hj]
    by_cases h : i ≤ j
    · exact Or.inl (Nat.pow_dvd_pow p h)
    · exact Or.inr (Nat.pow_dvd_pow p (by omega))
  rcases hd with hd|hd
  · have hf := Nat.mul_dvd_mul_left (residue B B a) hd
    rw [residueMul,he,residueMul] at hf
    exact Or.inl hf
  · have hf := Nat.mul_dvd_mul_left (residue B B b) hd
    rw [residueMul,← he,residueMul] at hf
    exact Or.inr hf

private theorem boundary {B a b : Nat} (hB : isPrimePower B)
    (ha : 0 < a) (ha' : a < B) (hb : 0 < b) (hb' : b < B) :
    qualified B a b 1 0 ↔ residue B B a = residue B B b ∧ a ∣ b := by
  rw [← matchPair (i:=1) (j:=1) hB ha ha' hb hb' (by decide) (by decide)]
  simp only [qualified,Nat.pow_one,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  exact ⟨fun h => ⟨⟨h.1,Nat.dvd_trans h.2 (Nat.dvd_mul_right _ _)⟩,h.2⟩,
         fun h => ⟨h.1.1,h.2⟩⟩

private theorem flipPair {B a b : Nat} (hB : isPrimePower B)
    (ha : 0 < a) (ha' : a < B) (hb : 0 < b) (hb' : b < B) :
    (if qualified B a b 1 0 then 1 else 0) + (if qualified B b a 1 0 then 1 else 0) =
      (if residue B B a = residue B B b then 1 else 0) + (if a=b then 1 else 0) := by
  simp only [boundary hB ha ha' hb hb',boundary hB hb hb' ha ha']
  by_cases h : a=b
  · subst b
    simp [Nat.dvd_refl]
  by_cases he : residue B B a = residue B B b
  · rcases matchOrdered hB he with hd|hd
    · have hn : ¬ b ∣ a := fun h' => h (Nat.dvd_antisymm hd h')
      simp [hd,hn,h,he]
    · have hn : ¬ a ∣ b := fun h' => h (Nat.dvd_antisymm h' hd)
      simp [hd,hn,h,he]
  · simp [he,Ne.symm he,h]

private theorem sumAdd (n : Nat) (f g : Nat → Nat) :
    sumPos n f + sumPos n g = sumPos n (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPos,sumPos,sumPos, ← ih]
    omega

private theorem sumSwap (n k : Nat) (f : Nat → Nat → Nat) :
    sumPos n (fun i => sumPos k (f i)) = sumPos k (fun j => sumPos n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumPos,sumZero]
  | succ n ih =>
    rw [sumPos,ih,sumAdd]
    rfl

private def matrixSum (m : Nat) (f : Nat → Nat → Nat) :=
  sumPos m fun a => sumPos m (f a)

private theorem matrixAdd (m : Nat) (f g : Nat → Nat → Nat) :
    matrixSum m f + matrixSum m g = matrixSum m (fun a b => f a b + g a b) := by
  unfold matrixSum
  rw [sumAdd]
  apply sumCongr
  intro a _ _
  exact sumAdd _ _ _

/-- At the minimum tail length, transposition accounts for all compatible
pairs once, with each diagonal pair counted twice. -/
theorem boundaryCount {B : Nat} (hB : isPrimePower B) :
    2 * pairCount B 1 0 = stepConstant B + (B-1) := by
  have hb0 := atLeastTwo hB
  let c := B-1
  let f := fun a b => if qualified B a b 1 0 then 1 else 0
  let g := fun a b => if residue B B a = residue B B b then 1 else 0
  let h := fun a b : Nat => if a=b then 1 else 0
  have hd : matrixSum c h = c := by
    apply Eq.trans _ (BaseCardinality.sumOnes c)
    apply sumCongr
    intro a ha ha'
    exact diagonalSum ha ha'
  rw [Nat.two_mul]
  change matrixSum c f + matrixSum c f = matrixSum c g + c
  calc
    _ = matrixSum c f + matrixSum c (fun a b => f b a) := by
      exact congrArg (Nat.add (matrixSum c f)) (sumSwap c c f)
    _ = matrixSum c g + matrixSum c h := by
      rw [matrixAdd,matrixAdd]
      apply sumCongr
      intro a ha ha'
      apply sumCongr
      intro b hb hb'
      dsimp only [c] at ha' hb'
      exact flipPair hB ha (by omega) hb (by omega)
    _ = _ := by rw [hd]

private theorem slide {B i t : Nat} (hB : isPrimePower B) (hi : 0 < i) :
    pairCount B (i+1) (t+1) = pairCount B i t := by
  have h := atLeastTwo hB
  apply sumCongr
  intro a ha _
  apply sumCongr
  intro b hb hb'
  have he : qualified B a b (i+1) (t+1) ↔ qualified B a b i t := by
    by_cases hl : i ≤ t+1
    · rw [normalized (by omega) (by omega) (by omega),normalized (by omega) hi hl,
          oneBase hB hb (by omega) a (i+1) (by omega),oneBase hB hb (by omega) a i hi,
          show t+1+1-(i+1)=t+1-i by omega]
    · constructor
      · intro hq
        have he := tailBound ha hb (by omega) hq
        omega
      · intro hq
        exact False.elim (hl (tailBound ha hb (by omega) hq))
  simp only [he]

private theorem sumSlide {r : Nat} {f g : Nat → Nat}
    (h : ∀ i, 0 < i → i ≤ r → g (i+1) = f i) :
    sumPos (r+1) g = sumPos r f + g 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hi := ih (fun i hi hj => h i hi (by omega))
    change sumPos (r+1) g + g (r+1+1) = sumPos r f + f (r+1) + g 1
    rw [hi,h (r+1) (by omega) (by omega)]
    omega

theorem stepFromOne {B : Nat} (hB : isPrimePower B) {n : Nat} (hn : 0 < n) :
    BaseCardinality.count B (n+2) = BaseCardinality.count B n + stepConstant B := by
  have hw : twoCount B (n+2) = twoCount B n + stepConstant B := by
    obtain ⟨r,rfl⟩ : ∃ r, n=r+1 := ⟨n-1,by omega⟩
    let f := fun d => pairCount B d (r-d)
    let g := fun d => pairCount B d (r+2-d)
    have hs : ∀ i, 0 < i → i ≤ r → g (i+1) = f i := by
      intro i hi hj
      dsimp only [g,f]
      rw [show r+2-(i+1)=r-i+1 by omega]
      exact slide hB hi
    have hz : g (r+2) = 0 := by
      apply pairZero
      omega
    have hk : g 1 = stepConstant B := by
      apply fullPowerPair hB (by omega)
      omega
    change sumPos (r+2) g = sumPos r f + stepConstant B
    rw [sumPos,hz,Nat.add_zero,sumSlide hs,hk]
  rw [BaseCardinality.count,if_neg (by omega : n+2 ≠ 0),BaseCardinality.count,
      if_neg (by omega : n ≠ 0),hw,Nat.add_assoc]

theorem powerFormula {B : Nat} (hB : isPrimePower B) (n : Nat) (hn : 0 < n) :
    2 * BaseCardinality.count B n =
      (n-1)*stepConstant B + (if n%2=0 then 3 else 2)*(B-1) := by
  induction n using Nat.strongInductionOn with
  | _ n ih =>
    by_cases h : n ≤ 2
    · have he : n=1 ∨ n=2 := by omega
      rcases he with rfl|rfl
      · simp [BaseCardinality.count,twoCount,sumPos]
      · have hq := boundaryCount hB
        change 2*(B-1+(0+pairCount B 1 0)) = 1*stepConstant B+3*(B-1)
        omega
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    have hm : 0 < m := by omega
    rw [stepFromOne hB hm,Nat.mul_add,ih m (by omega) hm,
        show m+2-1=m-1+2 by omega,Nat.add_mul,show (m+2)%2=m%2 by omega]
    omega

theorem powerExact {B : Nat} (hB : isPrimePower B) (n : Nat) (hn : 0 < n) :
    hasSize (memberAt B n)
      (((n-1)*stepConstant B + (if n%2=0 then 3 else 2)*(B-1))/2) := by
  rw [← powerFormula hB n hn]
  have h : (2 * BaseCardinality.count B n)/2 = BaseCardinality.count B n := by omega
  rw [h]
  exact exactCount hB n

end A383592.PrimePower

/-! Every prime power has the same three-test reduction as base ten. -/
namespace A383592.PrimePower
open DigitFactors A383592.BaseCount
set_option maxHeartbeats 1300000

theorem threeWeight {B : Nat} (hB : isPrimePower B) (w : List Nat)
    (hc : canonical B w) (he : three B w) : weight w = 1 ∨ weight w = 2 := by
  have hp : 0 < weight w := by
    obtain ⟨_,a,v,rfl,ha⟩ := hc
    rw [weight]
    split <;> omega
  by_cases hb : 2 < weight w
  · obtain ⟨a,b,d,k,y,t,h,_⟩ := cutOfThree hc he hb
    exact False.elim (impossible hB h)
  · omega

theorem threeQualified (B a b i t : Nat) (hB : 0 < B) (ha : 0<a) (hb : 0<b)
    (h : three B (two a b i t)) : qualified B a b (i+1) t := by
  obtain ⟨h1',_,h2'⟩ := h a b i _ ha hb rfl
  rw [twoValue] at h1' h2'
  rw [DigitFactors.read,readZero,lenZero,Nat.add_zero] at h2'
  have hd := Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hB) h2'
  refine ⟨(Nat.dvd_add_iff_left (Nat.dvd_refl b)).mpr hd,?_⟩
  rw [value,Nat.add_mul] at h1'
  exact (Nat.dvd_add_iff_right (Nat.dvd_trans
    (Nat.mul_dvd_mul_left a (Nat.pow_dvd_pow B (Nat.le_succ i)))
    (Nat.dvd_mul_right _ _))).mpr h1'

private theorem zeroFinish {s : List Nat} (h : weight s = 0) :
    s = zeros s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a = 0
    · subst a
      exact congrArg (List.cons 0) (ih (by simpa [weight] using h))
    · simp [weight,he] at h; omega

theorem goodIffThree {B : Nat} (hB : isPrimePower B) (w : List Nat) (hc : canonical B w) :
    good B w ↔ three B w := by
  have h0 := atLeastTwo hB
  refine ⟨fun h => edgesThree (by omega) (goodEdges h),?_⟩
  intro h
  have hw := threeWeight hB w hc h
  apply (classify _ hc (by omega)).mpr
  obtain ⟨hd,a,v,rfl,ha⟩ := hc
  obtain ⟨ha',hv⟩ := digitsCons hd
  rw [weight, if_neg (Nat.ne_of_gt ha)] at hw
  rcases hw with h1|h2
  · exact Or.inl ⟨a,v.length,ha,ha',congrArg (List.cons a) (zeroFinish (by omega))⟩
  obtain ⟨i,b,u,hv',hb⟩ := getSecond (w:=v) (by omega)
  subst v
  have hb' := (digitsCons (digitsSplit hv).2).1
  rw [wtAppend,wtZero,weight,if_neg (Nat.ne_of_gt hb)] at h2
  have he := zeroFinish (s:=u) (by omega)
  refine Or.inr ⟨a,b,i,u.length,ha,ha',hb,hb',?_,?_⟩
  · exact congrArg (fun s => a :: (zeros i ++ b :: s)) he
  · apply threeQualified B a b i u.length (by omega) ha hb
    exact (congrArg (fun s => three B (a :: (zeros i ++ b :: s))) he).mp h

theorem threeTests {B : Nat} (hB : isPrimePower B) (a b i : Nat) (v : List Nat)
    (ha : 0<a) (hb : 0<b) (hc : canonical B (a::(zeros i ++ b::v))) :
    good B (a::(zeros i ++ b::v)) ↔
      tests B a b i v (DigitFactors.read B (a::(zeros i ++ b::v))) :=
  (goodIffThree hB _ hc).trans (threeAt ha hb)

end A383592.PrimePower

/-!
An elementary expression in p and r for the coefficient of a prime-power base.
-/
namespace A383592.PowerCoefficient
open BaseCount PrimePower Enumeration
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

private theorem divisorIndex {p : Nat} (hp : isPrime p) (r : Nat) {u : Nat}
    (hu : u ∣ p^r) : ∃ j, u=p^j := by
  induction r generalizing u with
  | zero => exact ⟨0,Nat.eq_one_of_dvd_one hu⟩
  | succ r ih =>
    rcases comparable (primeIsPower hp) hu with h|h
    · rcases hp.2 _ h with e|e
      · exact ⟨0,e⟩
      · exact ⟨1,by rw [Nat.pow_one,e]⟩
    · obtain ⟨v,rfl⟩ := h
      rw [Nat.pow_succ,Nat.mul_comm p v] at hu
      have hl := hp.1
      obtain ⟨j,rfl⟩ := ih (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p) hu)
      exact ⟨j+1,by rw [Nat.pow_succ,Nat.mul_comm]⟩

private theorem increasing {p : Nat} (hp : 2 ≤ p) {i j : Nat} (h : i < j) :
    p^i < p^j := by
  have hp' : 0 < p := by omega
  have h1 := Nat.pow_pos (n:=i) hp'
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right hp' (i:=i+1) h)
  rw [Nat.pow_succ]
  have h2 := Nat.mul_le_mul_left (p^i) hp
  omega

private theorem sameExponent {p : Nat} (hp : 2 ≤ p) {i j : Nat} (h : p^i = p^j) :
    i = j := by
  by_cases h1 : i < j
  · exact False.elim (Nat.ne_of_lt (increasing hp h1) h)
  by_cases h2 : j < i
  · exact False.elim (Nat.ne_of_lt (increasing hp h2) h.symm)
  omega

/-- At a boundary pair one digit is the other digit times a power of p. -/
private theorem boundaryIndex {p r a b : Nat} (hp : isPrime p) (ha : 0 < a)
    (hb' : b < p^r) :
    qualified (p^r) a b 1 0 ↔ ∃ i, 0 < i ∧ i ≤ r ∧ b = a*p^(r-i) := by
  simp only [qualified,Nat.pow_one,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  constructor
  · rintro ⟨hd,u,hu⟩
    rw [hu] at hd
    obtain ⟨j,rfl⟩ := divisorIndex hp r (Nat.dvd_of_mul_dvd_mul_left ha hd)
    have hl : j < r := by
      by_cases hr : r ≤ j
      · have hp0 := hp.1
        have h1 := Nat.pow_le_pow_right (by omega : 0 < p) hr
        have h2 := Nat.le_mul_of_pos_left (p^j) ha
        omega
      · omega
    exact ⟨r-j,by omega,by omega,by rw [show r-(r-j)=j by omega]; exact hu⟩
  · rintro ⟨i,_,_,rfl⟩
    exact ⟨Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (Nat.sub_le _ _)),Nat.dvd_mul_right _ _⟩

private theorem sumAdd (n : Nat) (f g : Nat → Nat) :
    sumPos n f + sumPos n g = sumPos n (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPos,sumPos,sumPos, ← ih]
    omega

private theorem sumSwap (n k : Nat) (f : Nat → Nat → Nat) :
    sumPos n (fun i => sumPos k (f i)) = sumPos k (fun j => sumPos n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumPos,sumZero]
  | succ n ih =>
    rw [sumPos,ih,sumAdd]
    rfl

private theorem diagonalSum {n a : Nat} (ha : 0 < a) (hle : a ≤ n) :
    sumPos n (fun b => if a=b then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumPos]
    by_cases h : a = n+1
    · have hz : sumPos n (fun b => if a=b then 1 else 0) = sumPos n (fun _ => 0) := by
        apply sumCongr
        intro i _ hi
        rw [if_neg (by omega)]
      rw [hz,sumZero,if_pos h]
    · rw [if_neg h,ih (by omega)]

private theorem sumUpTo (n k v : Nat) :
    sumPos n (fun i => if i ≤ k then v else 0) = min n k * v := by
  induction n with
  | zero => simp [sumPos]
  | succ n ih =>
    rw [sumPos,ih]
    by_cases h : n+1 ≤ k
    · rw [if_pos h,Nat.min_eq_left h,Nat.min_eq_left (by omega : n ≤ k),Nat.succ_mul]
    · rw [if_neg h,Nat.min_eq_right (by omega : k ≤ n+1),Nat.min_eq_right (by omega : k ≤ n),Nat.add_zero]

private theorem indicatorIndex {p r a b : Nat} (hp : isPrime p) (ha : 0 < a)
    (hb' : b < p^r) :
    (if qualified (p^r) a b 1 0 then 1 else 0) =
      sumPos r (fun j => if b = a*p^(r-j) then 1 else 0) := by
  by_cases hc : qualified (p^r) a b 1 0
  · rw [if_pos hc]
    obtain ⟨i,hi,hi',he⟩ := (boundaryIndex hp ha hb').mp hc
    apply Eq.trans (diagonalSum hi hi').symm
    apply sumCongr
    intro j _ hj
    have h : i=j ↔ b=a*p^(r-j) := by
      constructor
      · rintro rfl
        exact he
      · intro h
        have hx := sameExponent hp.1 (Nat.mul_left_cancel ha (he.symm.trans h))
        omega
    simp only [h]
  · rw [if_neg hc]
    apply Eq.trans (sumZero r).symm
    apply sumCongr
    intro j hj hj'
    have hn : b ≠ a*p^(r-j) := fun he =>
      hc ((boundaryIndex hp ha hb').mpr ⟨j,hj,hj',he⟩)
    rw [if_neg hn]

private theorem indicatorValue {n x : Nat} (hx : 0 < x) :
    sumPos n (fun b => if b=x then 1 else 0) = if x ≤ n then 1 else 0 := by
  by_cases h : x ≤ n
  · rw [if_pos h]
    apply Eq.trans _ (diagonalSum hx h)
    apply sumCongr
    intro j _ _
    simp only [eq_comm]
  · rw [if_neg h]
    apply Eq.trans _ (sumZero n)
    apply sumCongr
    intro j _ hj
    rw [if_neg (by omega)]

private theorem powerRow {p r a : Nat} (hp : isPrime p) (ha : 0 < a) :
    (sumPos (p^r-1) (fun b => if qualified (p^r) a b 1 0 then 1 else 0)) =
    (sumPos r (fun i => if a*p^(r-i) ≤ p^r-1 then 1 else 0)) := by
  have hp' := hp.1
  let f := fun b i => if b = a*p^(r-i) then 1 else 0
  have he :
      (sumPos (p^r-1) (fun b => if qualified (p^r) a b 1 0 then 1 else 0)) =
      sumPos (p^r-1) (fun b => sumPos r (f b)) := by
    apply sumCongr
    intro b hb hb'
    exact indicatorIndex hp ha (by omega)
  rw [he,sumSwap _ _ f]
  apply sumCongr
  intro i _ _
  exact indicatorValue (Nat.mul_pos ha (Nat.pow_pos (by omega : 0 < p)))

private theorem powerColumn {p r i : Nat} (hp : isPrime p) (hi : i ≤ r) :
    sumPos (p^r-1) (fun a => if a*p^(r-i) ≤ p^r-1 then 1 else 0) = p^i-1 := by
  have hp' := hp.1
  have hp0 : 0 < p := by omega
  have hlt := Nat.pow_le_pow_right hp0 hi
  have he : p^r = p^i * p^(r-i) := by rw [← Nat.pow_add, Nat.add_sub_of_le hi]
  have hz := Nat.pow_pos (n:=r-i) hp0
  have h1 :
      sumPos (p^r-1) (fun a => if a*p^(r-i) ≤ p^r-1 then 1 else 0) =
      sumPos (p^r-1) (fun a => if a ≤ p^i-1 then 1 else 0) := by
    apply sumCongr
    intro a ha _
    have h : a*p^(r-i) ≤ p^r-1 ↔ a ≤ p^i-1 := by
      constructor
      · intro h
        have hl : a*p^(r-i) < p^i*p^(r-i) := by
          have hpos := Nat.mul_pos ha hz
          omega
        have hv := Nat.lt_of_mul_lt_mul_right hl
        omega
      · intro h
        have hv := Nat.mul_lt_mul_of_pos_right (by omega : a < p^i) hz
        omega
    simp only [h]
  rw [h1,sumUpTo,Nat.min_eq_right (by omega : p^i-1 ≤ p^r-1),Nat.mul_one]

theorem boundarySum {p : Nat} (hp : isPrime p) (r : Nat) :
    pairCount (p^r) 1 0 = sumPos r (fun i => p^i-1) := by
  let f := fun a i => if a*p^(r-i) ≤ p^r-1 then 1 else 0
  have he : pairCount (p^r) 1 0 = sumPos (p^r-1) (fun a => sumPos r (f a)) := by
    apply sumCongr
    intro a ha _
    exact powerRow hp ha
  rw [he,sumSwap _ _ f]
  apply sumCongr
  intro i _ hi
  exact powerColumn hp hi

private theorem geometric {p : Nat} (hp : 2 ≤ p) (r : Nat) :
    (sumPos r (fun i => p^i-1) + r)*p + p =
      (sumPos r (fun i => p^i-1) + r) + p^r*p := by
  induction r with
  | zero => simp [sumPos]
  | succ r ih =>
    have h : sumPos (r+1) (fun i => p^i-1) + (r+1) =
        sumPos r (fun i => p^i-1) + r + p^(r+1) := by
      have hz := Nat.pow_pos (n:=r+1) (by omega : 0 < p)
      rw [sumPos]
      omega
    rw [h,Nat.add_mul,Nat.pow_succ]
    omega

theorem coefficientIdentity {p r : Nat} (hp : isPrime p) (hr : 0 < r) :
    (stepConstant (p^r)+2*r)*(p-1)=(p+1)*(p^r-1) := by
  have hB : isPrimePower (p^r) := ⟨p,r,hp,hr,rfl⟩
  have hs := boundaryCount hB
  rw [boundarySum hp r] at hs
  have hm := congrArg (fun x => x*p) hs
  dsimp only at hm
  rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_sub_right_distrib,Nat.one_mul] at hm
  have hg := geometric hp.1 r
  rw [Nat.add_mul] at hg
  have hb := atLeastTwo hB
  have hh := Nat.mul_le_mul_right p (show 1 ≤ p^r by omega)
  rw [Nat.one_mul] at hh
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.mul_assoc,
      Nat.add_mul p 1,Nat.one_mul,Nat.mul_comm p (p^r-1),Nat.mul_sub_right_distrib,Nat.one_mul]
  omega

theorem coefficient {p r : Nat} (hp : isPrime p) (hr : 0 < r) :
    stepConstant (p^r) = (p+1)*(p^r-1)/(p-1)-2*r := by
  have h := hp.1
  rw [← coefficientIdentity hp hr, Nat.mul_div_cancel _ (by omega : 0 < p-1)]
  omega

theorem closed {p r : Nat} (hp : isPrime p) (hr : 0 < r) (n : Nat) (hn : 0 < n) :
    hasSize (PrimePower.memberAt (p^r) n)
      (((n-1)*((p+1)*(p^r-1)/(p-1)-2*r) + (if n%2=0 then 3 else 2)*(p^r-1))/2) := by
  rw [← coefficient hp hr]
  exact powerExact ⟨p,r,hp,hr,rfl⟩ n hn

end A383592.PowerCoefficient

namespace A383592
theorem sameAt (B n : Nat) : PrimePower.memberAt B n = AllBases.memberAt B n := rfl
theorem total_prime_power {p r : Nat} (hp : PrimePower.isPrime p) (hr : 0 < r)
    (n : Nat) (hn : 0 < n) :
    AllBases.total (p^r) n =
      (((n-1)*((p+1)*(p^r-1)/(p-1)-2*r) + (if n%2=0 then 3 else 2)*(p^r-1))/2) := by
  have hB := PrimePower.atLeastTwo (show PrimePower.isPrimePower (p^r) from ⟨p,r,hp,hr,rfl⟩)
  exact Enumeration.uniqueSize (AllBases.totalCorrect hB n) (PowerCoefficient.closed hp hr n hn)
end A383592

#print axioms A383592.BaseCount.sumSquares
#print axioms A383592.BaseCount.decimalK
#print axioms A383592.BaseCount.classify
#print axioms A383592.BaseCardinality.exactCount
#print axioms A383592.Bounds.isolate
#print axioms A383592.Bounds.bothGaps
#print axioms A383592.Bounds.coreBound
#print axioms A383592.Padding.paddedIff
#print axioms A383592.Padding.shorten
#print axioms A383592.FiniteWords.checkWordIff
#print axioms A383592.FiniteWords.sixExample
#print axioms A383592.AllBases.extraStep
#print axioms A383592.AllBases.finiteTest
#print axioms A383592.AllBases.totalCorrect
#print axioms A383592.AllBases.totalStep
#print axioms A383592.AllBases.totalSquares
#print axioms A383592.AllBases.eventual
#print axioms A383592.AllBases.specializes
#print axioms A383592.Families.family
#print axioms A383592.Families.unbounded
#print axioms A383592.PrimePower.goodIffEdges
#print axioms A383592.PrimePower.threeTests
#print axioms A383592.PrimePower.powerClassify
#print axioms A383592.PrimePower.primeExact
#print axioms A383592.PrimePower.powerExact
#print axioms A383592.PowerCoefficient.coefficient
#print axioms A383592.PowerCoefficient.closed
#print axioms A383592.total_prime_power
