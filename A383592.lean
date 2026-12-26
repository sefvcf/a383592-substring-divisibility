import Lean

/-!
# Decimal integers divisible by every positive substring value

Problem and decimal observation: Rémy Sigrist, OEIS A383592,
https://oeis.org/A383592 (revision 16), observation entered May 2, 2025.
Background: OEIS A175381, A178157, A178158.  See PriorArt.zh.md.
Proof and formalization for review. Lean 4.8.0, no Mathlib.

Main declarations:
* A383592.integerVersion: the exact decimal statement for every positive integer
* A383592.Parameters.threeTests: check just three specified factors
* A383592.Parameters.goodIffEdges: an equivalent prefix/suffix criterion
* A383592.Parameters.classify: necessary and sufficient digit patterns
* A383592.Cardinality.exactCount and closedForm: count of actual integers

The only bounded search in the structural argument is over the two leading
nonzero digits, a gap in [1,3] proved sufficient, and two primes dividing ten.
There is no cap on input length, suffix length, or number of trailing zeros.
-/

namespace A383592
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem tenpos (n : Nat) : 0 < 10^n := Nat.pow_pos (by decide)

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

private theorem baseChoice {y : Nat} (hz : y%10 ≠ 0) :
    ∃ p q : Nat, ((p=2 ∧ q=5) ∨ (p=5 ∧ q=2)) ∧ y.gcd q = 1 := by
  by_cases h : y % 2 = 1
  · exact ⟨5,2,Or.inr ⟨rfl,rfl⟩,by rw [Nat.gcd_comm, Nat.gcd_rec 2 y,h]; decide⟩
  · refine ⟨2,5,Or.inl ⟨rfl,rfl⟩,?_⟩
    rw [Nat.gcd_comm, Nat.gcd_rec 5 y]
    have : y%5=1 ∨ y%5=2 ∨ y%5=3 ∨ y%5=4 := by omega
    rcases this with hh|hh|hh|hh <;> rw [hh] <;> decide

private theorem suffixFactor {a b d k y p q : Nat}
    (hk : 0 < k) (hpq : p*q=10) (hc : y.gcd q = 1)
    (hs : b*10^k+y ∣ (a*10^d+b)*10^k+y) :
    ∃ L, a*p^(d+k)=(b*10^k+y)*L := by
  have h : b*10^k+y ∣ a*10^(d+k) := by
    rw [Nat.pow_add, ← Nat.mul_assoc]
    apply (Nat.dvd_add_iff_left (Nat.dvd_refl (b*10^k+y))).mpr
    rwa [Nat.add_mul, Nat.add_assoc] at hs
  have hq : q ∣ 10^k := by
    have hv : q ∣ 10 := hpq ▸ Nat.dvd_mul_left q p
    have ht : 10^1 ∣ 10^k := Nat.pow_dvd_pow 10 hk
    rw [Nat.pow_one] at ht
    exact Nat.dvd_trans hv ht
  have hg : (b*10^k+y).gcd q = 1 := by
    obtain ⟨c,hh⟩ := Nat.dvd_trans hq (Nat.dvd_mul_left (10^k) b)
    rw [hh,Nat.mul_comm q c,Nat.add_comm,Nat.gcd_comm,Nat.gcd_add_mul_self,Nat.gcd_comm,hc]
  have he : 10^(d+k)=p^(d+k)*q^(d+k) := by rw [← hpq,Nat.mul_pow]
  rw [he, ← Nat.mul_assoc] at h
  exact cancelPowers hg h

private theorem isolate {a b d k y p q L : Nat} (ha : 0 < a)
    (hy : 0 < y) (hy' : y < 10^k)
    (hp : 0 < p) (hpq : p*q=10)
    (hs : a*p^(d+k)=(b*10^k+y)*L) :
    ∃ h, 0 < h ∧ h < L*q^k ∧ a*p^d = h+b*(L*q^k) ∧ L*y=h*p^k := by
  have hL : 0 < L := by
    have hl := Nat.mul_pos ha (Nat.pow_pos (n:=d+k) hp)
    rw [hs] at hl
    by_cases he : L=0
    · simp [he] at hl
    · omega
  have e : a*p^d*p^k = b*(L*q^k)*p^k + L*y := by
    calc
    _ = (b*10^k+y)*L := by rw [Nat.mul_assoc, ← Nat.pow_add, hs]
    _ = b*(L*q^k)*p^k + L*y := by
      rw [Nat.add_mul,← hpq,Nat.mul_pow,Nat.mul_comm y L]
      congr 1
      ac_rfl
  have e' : b*(L*q^k) < a*p^d := by
    have hp' := Nat.mul_pos hL hy
    apply Nat.lt_of_mul_lt_mul_right (a:=p^k)
    omega
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt e')
  have hyh : L*y = h*p^k := by
    rw [hh,Nat.add_mul] at e
    omega
  refine ⟨h,by omega,?_,by omega,hyh⟩
  have hh' := Nat.mul_lt_mul_of_pos_left hy' hL
  apply Nat.lt_of_mul_lt_mul_right (a:=p^k)
  rw [← hyh]
  rw [← hpq,Nat.mul_pow] at hh'
  have hq : L*q^k*p^k = L*(p^k*q^k) := by ac_rfl
  rwa [hq]

private theorem extractDivisor {a b d k y t p L h R : Nat}
    (hP : a*10^d+b ∣ ((a*10^d+b)*10^k+y)*10^t)
    (hR : R ∣ a*10^d+b) (hc : R.gcd 10 = 1)
    (hp : p ∣ 10) (hy : L*y = h*p^k) : R ∣ h := by
  have hm := cancelPowers hc (Nat.dvd_trans hR hP)
  have hx := (Nat.dvd_add_iff_right (Nat.dvd_trans hR (Nat.dvd_mul_right _ (10^k)))).mpr hm
  have hw := Nat.dvd_trans hx (Nat.dvd_mul_left y L)
  rw [hy] at hw
  have hcp : R.gcd p = 1 := by
    have hh := Nat.dvd_gcd (Nat.gcd_dvd_left R p) (Nat.dvd_trans (Nat.gcd_dvd_right R p) hp)
    rw [hc] at hh
    exact Nat.dvd_one.mp hh
  exact cancelPowers hcp hw

private theorem digitSplit {b : Nat} (hb : 0 < b) (hb' : b < 10) :
    ∃ g c r, 1000 = g*c ∧ b = g*r ∧ r.gcd 10 = 1 ∧ g ≤ 9 := by
  have h : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> subst b
  · exact ⟨1,1000,1,by decide⟩
  · exact ⟨2,500,1,by decide⟩
  · exact ⟨1,1000,3,by decide⟩
  · exact ⟨4,250,1,by decide⟩
  · exact ⟨5,200,1,by decide⟩
  · exact ⟨2,500,3,by decide⟩
  · exact ⟨1,1000,7,by decide⟩
  · exact ⟨8,125,1,by decide⟩
  · exact ⟨1,1000,9,by decide⟩

private theorem gapBound {a b d k y t p L h : Nat}
    (hb : 0 < b) (hb' : b < 10)
    (hP : a*10^d+b ∣ ((a*10^d+b)*10^k+y)*10^t)
    (hp : p ∣ 10) (hp' : p ≤ 5)
    (hy : L*y = h*p^k) (hh : 0 < h) (hh' : h < a*p^d) : d ≤ 3 := by
  by_cases hd : d ≤ 3
  · exact hd
  exfalso
  obtain ⟨g,c,r,hc,hr,hg,hg'⟩ := digitSplit hb hb'
  let R := r + (a*10^(d-4)*c)*10
  have e : a*10^d+b=R*g := by
    have he : 10^d=10^(d-4)*1000*10 := by
      have hm := Nat.pow_add 10 (d-4) 4
      rw [Nat.sub_add_cancel (by omega : 4 ≤ d)] at hm
      rw [hm, Nat.mul_assoc]
    dsimp only [R]
    rw [he,hc,hr,Nat.add_mul]
    ac_rfl
  have he : R.gcd 10 = 1 := by
    dsimp only [R]
    rwa [Nat.gcd_comm,Nat.gcd_add_mul_self,Nat.gcd_comm]
  have hdv : R ∣ a*10^d+b := ⟨g,e⟩
  have hl := Nat.le_of_dvd hh (extractDivisor hP hdv he hp hy)
  have hm := Nat.mul_le_mul (Nat.le_trans hl (Nat.le_of_lt hh')) hg'
  have he2 : 9 ≤ 2^d := Nat.le_trans (by decide : 9 ≤ 2^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : a*p^d*9 ≤ a*10^d := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hp' d) he2)
      (by rw [← Nat.mul_pow]; exact Nat.le_refl _)
  omega

private def corePart (a b d : Nat) : Nat :=
  (a*10^d+b) / Nat.gcd (a*10^d+b) (10^13)

private def admissible (p a b d : Nat) : Prop :=
  let R := corePart a b d
  R ∣ a*10^d+b ∧ R.gcd 10 = 1 ∧ ((b+1)*R < a*p^d →
  (p=2 ∧ a=3 ∧ b=2 ∧ d=1 ∧ R=1) ∨
  (p=2 ∧ a=6 ∧ b=4 ∧ d=1 ∧ R=1) ∨
  (p=5 ∧ a=2 ∧ b=5 ∧ d=1 ∧ R=1) ∨
  (p=5 ∧ a=3 ∧ b=2 ∧ d=1 ∧ R=1) ∨
  (p=5 ∧ a=6 ∧ b=4 ∧ d=1 ∧ R=1) ∨
  (p=5 ∧ a=7 ∧ b=2 ∧ d=1 ∧ R=9) ∨
  (p=5 ∧ a=7 ∧ b=4 ∧ d=2 ∧ R=11) ∨
  (p=5 ∧ a=7 ∧ b=5 ∧ d=1 ∧ R=3) ∨
  (p=5 ∧ a=9 ∧ b=6 ∧ d=1 ∧ R=3))

private instance (p a b d : Nat) : Decidable (admissible p a b d) := by
  unfold admissible
  infer_instance

private def allUpTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f (n+1) && allUpTo n f

private theorem allUpTo_spec {n x : Nat} {f : Nat → Bool}
    (h : allUpTo n f = true) (hx : 0 < x) (hh : x ≤ n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allUpTo,Bool.and_eq_true] at h
    by_cases e : x=n+1
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)

private theorem allCases : (allUpTo 9 fun a =>
    allUpTo 9 fun b => allUpTo 3 fun d =>
    decide (admissible 2 a b d ∧ admissible 5 a b d)) = true := by
  decide

private theorem exceptional {a b d p q h Q : Nat}
    (ha : 0 < a) (ha' : a < 10) (hb : 0 < b) (hb' : b < 10) (hd : 0 < d)
    (hd' : d ≤ 3) (hpq : (p=2 ∧ q=5) ∨ (p=5 ∧ q=2))
    (hh : 0 < h) (hh' : h < Q) (he : a*p^d = h+b*Q) (hq : q ∣ Q)
    (hx : ∀ R, R ∣ a*10^d+b → R.gcd 10 = 1 → R ∣ h) :
    p=5 ∧ q=2 ∧ a=3 ∧ b=2 ∧ d=1 ∧ h=3 ∧ Q=6 := by
  have ht := of_decide_eq_true (allUpTo_spec
    (allUpTo_spec (allUpTo_spec allCases ha (by omega)) hb (by omega)) hd hd')
  have hm : admissible p a b d := by
    rcases hpq with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ht.1
    · exact ht.2
  dsimp only [admissible] at hm
  obtain ⟨h1,h2,h3⟩ := hm
  have HR := hx _ h1 h2
  have hbnd := Nat.le_of_dvd hh HR
  have hlt : (b+1)*corePart a b d < a*p^d := by
    have hl := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hbnd hh') hb
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have ht' := h3 hlt
  rw [Nat.dvd_iff_mod_eq_zero] at hq HR
  clear ht h1 h2 h3 hbnd hlt hx
  rcases ht' with e|e|e|e|e|e|e|e|e <;>
    obtain ⟨rfl,rfl,rfl,rfl,hr⟩ := e <;> rw [hr] at HR <;>
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at he <;>
    rcases hpq with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

private theorem exceptionalImpossible {y k t L : Nat} (hk : 0 < k)
    (he : L*2^k=6) (hy : L*y=3*5^k)
    (hA : 3 ∣ ((3*10^1+2)*10^k+y)*10^t) : False := by
  have ek : k = 1 := by
    by_cases h2 : 2 ≤ k
    · have hf := Nat.dvd_trans (Nat.pow_dvd_pow 2 h2) (Nat.dvd_mul_left (2^k) L)
      rw [he] at hf
      exact absurd hf (by decide)
    · omega
  subst k
  rw [Nat.pow_one] at he hy
  have : L=3 := by omega
  subst L
  have : y=5 := by omega
  subst y
  have hf := cancelPowers (by decide : Nat.gcd 3 10 = 1) hA
  exact absurd hf (by decide)

/-- The initial digit, first two nonzero digits with their intervening zeros,
and the whole suffix beginning at the second nonzero digit already exclude
every decimal expansion with at least three nonzero digits. -/
theorem noThree (a b d k y t : Nat) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) (hd : 0 < d) (hk : 0 < k)
    (hy : 0 < y) (hy' : y < 10^k) (hz : y % 10 ≠ 0)
    (hA : a ∣ ((a*10^d+b)*10^k+y)*10^t)
    (hP : a*10^d+b ∣ ((a*10^d+b)*10^k+y)*10^t)
    (hS : (b*10^k+y)*10^t ∣ ((a*10^d+b)*10^k+y)*10^t) : False := by
  obtain ⟨p,q,hpq,hc⟩ := baseChoice hz
  have hm : p*q=10 := by
    rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hp : 0 < p := by omega
  have hp' : p ∣ 10 := ⟨q,hm.symm⟩
  have hs := Nat.dvd_of_mul_dvd_mul_right (tenpos t) hS
  obtain ⟨L,hL⟩ := suffixFactor hk hm hc hs
  obtain ⟨h,hh,hh',he,hyh⟩ := isolate ha hy hy' hp hm hL
  have hbq : 0 < b*(L*q^k) := Nat.mul_pos hb (by omega)
  have hd' := gapBound hb hb' hP hp' (by omega) hyh hh (by omega)
  have hq : q ∣ L*q^k := by
    have h1 : q^1 ∣ q^k := Nat.pow_dvd_pow q hk
    rw [Nat.pow_one] at h1
    exact Nat.dvd_trans h1 (Nat.dvd_mul_left _ L)
  have hz := exceptional ha ha' hb hb' hd hd' hpq hh hh' he hq
    (fun _ h1 h2 => extractDivisor hP h1 h2 hp' hyh)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,h6⟩ := hz
  exact exceptionalImpossible hk h6 hyh hA

end A383592

/-!
A383592.  An arithmetic bridge from digit strings, valid in any base.
Lists of digits are in normal reading order. A substring is a contiguous factor.
-/
namespace DigitFactors

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def read (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: w => a * B ^ w.length + read B w

def weight : List Nat → Nat
  | [] => 0
  | a :: w => (if a = 0 then 0 else 1) + weight w

def digits (B : Nat) (w : List Nat) : Prop := ∀ a ∈ w, a < B
def good (B : Nat) (w : List Nat) : Prop :=
  ∀ l s r : List Nat, w = l ++ s ++ r → 0 < read B s → read B s ∣ read B w

def canonical (B : Nat) (w : List Nat) : Prop :=
  digits B w ∧ ∃ a t, w = a :: t ∧ 0 < a

def zeros : Nat → List Nat
  | 0 => []
  | d+1 => 0 :: zeros d

@[simp] theorem lenZero (d : Nat) : (zeros d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [zeros, ih]

@[simp] theorem readZero (B d : Nat) : read B (zeros d) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [zeros, read, ih]

@[simp] theorem wtZero (d : Nat) : weight (zeros d) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [zeros, weight, ih]

theorem readAppend (B : Nat) (v w : List Nat) :
    read B (v ++ w) = read B v * B ^ w.length + read B w := by
  induction v with
  | nil => simp [read]
  | cons a v ih =>
    rw [List.cons_append, read, ih, read, List.length_append, Nat.pow_add, Nat.add_mul,
        Nat.mul_assoc, Nat.add_assoc]

theorem wtAppend (v w : List Nat) :
    weight (v ++ w) = weight v + weight w := by
  induction v with
  | nil => simp [weight]
  | cons a v ih => rw [List.cons_append, weight, ih, weight, Nat.add_assoc]

theorem small {B : Nat} {w : List Nat} (hw : digits B w) :
    read B w < B ^ w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht := ih (fun b hb => hw b (by simp [hb]))
    have hi := Nat.mul_le_mul_right (B^w.length) (show a+1 ≤ B from ha)
    rw [Nat.add_mul, Nat.one_mul] at hi
    rw [read, List.length_cons, Nat.pow_succ, Nat.mul_comm (B^w.length)]
    omega

theorem getSecond {w : List Nat} (hw : weight w > 0) :
    ∃ i b v, w = zeros i ++ b :: v ∧ 0 < b := by
  induction w with
  | nil => simp [weight] at hw
  | cons b w ih =>
    by_cases h : b = 0
    · subst b
      obtain ⟨i,c,v,hv,hc⟩ := ih (by simpa [weight] using hw)
      exact ⟨i+1,c,v,by rw [hv]; rfl,hc⟩
    · exact ⟨0,b,w,rfl,Nat.pos_of_ne_zero h⟩

theorem getLast {w : List Nat} (hw : weight w > 0) :
    ∃ v c t, w = (v ++ [c]) ++ zeros t ∧ 0 < c := by
  induction w with
  | nil => simp [weight] at hw
  | cons a w ih =>
    by_cases h : weight w > 0
    · obtain ⟨v,c,t,he,hc⟩ := ih h
      exact ⟨a::v,c,t,by rw [he]; rfl,hc⟩
    · have hw0 : w = zeros w.length := by
        clear hw ih
        induction w with
        | nil => rfl
        | cons x w ih =>
          by_cases hx : x = 0
          · subst x
            have e := ih (by simpa [weight] using h)
            exact congrArg (List.cons 0) e
          · simp [weight, hx] at h; omega
      have ha : 0 < a := by
        by_cases ha : a = 0
        · subst a; simp [weight] at hw; contradiction
        · omega
      exact ⟨[],a,w.length,congrArg (List.cons a) hw0,ha⟩

theorem digitsSplit {B : Nat} {v w : List Nat} (hw : digits B (v ++ w)) :
    digits B v ∧ digits B w := by
  induction v with
  | nil => exact ⟨by simp [digits],hw⟩
  | cons a v ih =>
    have ha := hw a (by simp)
    have ⟨hv,hs⟩ := ih (fun b hb => hw b (by simp [hb]))
    refine ⟨?_,hs⟩
    intro b hb
    rcases List.mem_cons.mp hb with e | h
    · exact e.symm ▸ ha
    · exact hv b h

theorem digitsCons {B a : Nat} {w : List Nat} (hw : digits B (a :: w)) :
    a < B ∧ digits B w :=
  ⟨hw a (by simp),fun b hb => hw b (by simp [hb])⟩

theorem endsNZ {B c : Nat} (v : List Nat) (hc : c < B) :
    read B (v ++ [c]) % B = c := by
  rw [readAppend]
  simp [read, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

structure Cut (B a b d k y t : Nat) : Prop where
  ha : 0 < a
  ha' : a < B
  hb : 0 < b
  hb' : b < B
  hd : 0 < d
  hk : 0 < k
  hy : 0 < y
  hy' : y < B^k
  hz : y % B ≠ 0
  hA : a ∣ ((a*B^d+b)*B^k+y)*B^t
  hP : a*B^d+b ∣ ((a*B^d+b)*B^k+y)*B^t
  hS : (b*B^k+y)*B^t ∣ ((a*B^d+b)*B^k+y)*B^t

def edges (B : Nat) (w : List Nat) : Prop :=
  (∀ p r : List Nat, w = p ++ r → 0 < read B p → read B p ∣ read B w) ∧
  (∀ a : Nat, ∀ v : List Nat, w = a :: v → 0 < read B v → read B v ∣ read B w)

theorem goodEdges {B : Nat} {w : List Nat} (h : good B w) : edges B w := by
  refine ⟨fun p r e => h [] p r e,?_⟩
  intro a v e
  exact h [a] v [] (by simpa using e)

/-- The two adjacent prefixes straddling the second nonzero digit,
and the suffix starting at that digit. -/
def tests (B a b i : Nat) (v : List Nat) (n : Nat) : Prop :=
  a*B^i ∣ n ∧ (a*B^(i+1)+b) ∣ n ∧ read B (b::v) ∣ n

/-- This is vacuous for a single nonzero digit. Otherwise the split is unique. -/
def three (B : Nat) (w : List Nat) : Prop :=
  ∀ a b i v, 0<a → 0<b → w = a::(zeros i ++ b::v) →
    tests B a b i v (read B w)

theorem splitUnique {i j b e : Nat} {v u : List Nat} (hb : 0<b) (he : 0<e)
    (h : zeros i ++ b::v = zeros j ++ e::u) : i=j ∧ b=e ∧ v=u := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,List.cons.inj h⟩
    | succ j =>
      have h0 : b=0 := (List.cons.inj h).1
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have h0 : 0=e := (List.cons.inj h).1
      omega
    | succ j =>
      obtain ⟨hij,hw⟩ := ih (j:=j) (List.cons.inj h).2
      exact ⟨congrArg Nat.succ hij,hw⟩

theorem threeAt {B a b i : Nat} {v : List Nat} (ha : 0<a) (hb : 0<b) :
    three B (a::(zeros i ++ b::v)) ↔
      tests B a b i v (read B (a::(zeros i ++ b::v))) := by
  refine ⟨fun h => h a b i v ha hb rfl,?_⟩
  intro h c e j u _ he hw
  obtain ⟨rfl,ht⟩ := List.cons.inj hw
  obtain ⟨rfl,rfl,rfl⟩ := splitUnique hb he ht
  exact h

theorem edgesThree {B : Nat} {w : List Nat} (hB : 0 < B) (hg : edges B w) :
    three B w := by
  rintro a b i v ha hb rfl
  have hA := hg.1 (a::zeros i) (b::v) rfl
  have hP := hg.1 (a::(zeros i ++ [b])) v (by simp)
  have hS := hg.2 a (zeros i ++ b::v) rfl
  have eP : read B (a::(zeros i ++ [b])) = a*B^(i+1)+b := by simp [read,readAppend]
  rw [read,readZero,lenZero,Nat.add_zero] at hA
  rw [eP] at hP
  rw [readAppend,readZero,Nat.zero_mul,Nat.zero_add] at hS
  exact ⟨hA (Nat.mul_pos ha (Nat.pow_pos hB)),hP (Nat.add_pos_right _ hb),
    hS (Nat.add_pos_left (Nat.mul_pos hb (Nat.pow_pos hB)) _)⟩

theorem cutOfThree {B : Nat} {w : List Nat} (hc : canonical B w) (goodw : three B w)
    (h3 : 2 < weight w) :
    ∃ a b d k y t, Cut B a b d k y t ∧ w.length = 1+d+k+t ∧
      ∃ u c, w = (u ++ [c]) ++ zeros t ∧ 0 < c := by
  obtain ⟨hdig, a,w,rfl,ha⟩ := hc
  have ⟨ha',hw⟩ := digitsCons hdig
  have hw2 : 1 < weight w := by
    rw [weight] at h3; split at h3 <;> omega
  obtain ⟨i,b,u,rfl,hb⟩ := getSecond (show 0 < weight w by omega)
  have ⟨hb',hu⟩ := digitsCons (digitsSplit hw).2
  have hu' : 0 < weight u := by
    rw [wtAppend,wtZero,weight] at hw2; split at hw2 <;> omega
  obtain ⟨v,c,t,rfl,hc⟩ := getLast hu'
  let W := v ++ [c]
  let y := read B W
  let k := W.length
  have hv : digits B W := (digitsSplit hu).1
  have hc' : c < B := (digitsCons (digitsSplit hv).2).1
  have hk : 0 < k := by simp [k,W]
  have hy' : y < B ^ k := small hv
  have hlast : y % B = c := endsNZ v hc'
  have hz : y % B ≠ 0 := by omega
  have hy : 0 < y := by
    by_cases h0 : y = 0
    · simp [h0] at hz
    · omega
  let P := a :: (zeros i ++ [b])
  let S := (b :: W) ++ zeros t
  have hp : read B P = a*B^(i+1)+b := by
    simp [P,read, readAppend]
  have hs : read B S = (b*B^k+y)*B^t := by
    rw [show S = (b::W) ++ zeros t from rfl,readAppend,readZero,lenZero, Nat.add_zero,read]
  have hw1 : a :: (zeros i ++ b :: (v ++ [c] ++ zeros t)) =
      P ++ W ++ zeros t := by simp [P,W]
  have hvv : read B (a :: (zeros i ++ b :: (v ++ [c] ++ zeros t))) =
      ((a*B^(i+1)+b)*B^k+y)*B^t := by
    rw [hw1, readAppend, readZero, Nat.add_zero, lenZero,readAppend,hp]
  refine ⟨a,b,i+1,k,y,t,⟨ha,ha',hb,hb',by omega,hk,hy,hy',hz,?_,?_,?_⟩,?_,?_⟩
  · have h := (goodw a b i _ ha hb rfl).1
    rw [hvv] at h
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) h
  · have h := (goodw a b i _ ha hb rfl).2.1
    rwa [hvv] at h
  · have h := (goodw a b i _ ha hb rfl).2.2
    rw [hvv] at h
    rw [← hs]
    exact h
  · simp only [hw1,List.length_append, P, List.length_cons, List.length_nil, lenZero]
    omega
  · exact ⟨a :: (zeros i ++ b :: v),c,by simp,hc⟩

theorem cutOfEdges {B : Nat} {w : List Nat} (hc : canonical B w) (goodw : edges B w)
    (h3 : 2 < weight w) :
    ∃ a b d k y t, Cut B a b d k y t ∧ w.length = 1+d+k+t ∧
      ∃ u c, w = (u ++ [c]) ++ zeros t ∧ 0 < c := by
  have hp : 0 < B := by
    obtain ⟨hd,a,t,rfl,ha⟩ := hc
    exact Nat.lt_trans ha (digitsCons hd).1
  exact cutOfThree hc (edgesThree hp goodw) h3

end DigitFactors

namespace A383592
open DigitFactors

theorem threeWeight (w : List Nat) (hc : canonical 10 w) (hg : three 10 w) :
    weight w = 1 ∨ weight w = 2 := by
  have hp : 0 < weight w := by
    obtain ⟨_,a,v,rfl,ha⟩ := hc
    rw [weight]
    split <;> omega
  by_cases hb : 2 < weight w
  · obtain ⟨a,b,d,k,y,t,h,_⟩ := cutOfThree hc hg hb
    exact False.elim (noThree a b d k y t h.ha h.ha' h.hb h.hb' h.hd h.hk h.hy h.hy' h.hz h.hA h.hP h.hS)
  · omega

theorem edgeWeight (w : List Nat) (hc : canonical 10 w) (hg : edges 10 w) :
    weight w = 1 ∨ weight w = 2 :=
  threeWeight w hc (edgesThree (by decide) hg)

/-- The original assertion on arbitrary-length canonical decimal strings. -/
theorem decimal (w : List Nat) (hc : canonical 10 w) (hg : good 10 w) :
    weight w = 1 ∨ weight w = 2 :=
  edgeWeight w hc (goodEdges hg)

end A383592

/-!
Canonical expansions and the literal "decimal expansion appears" formulation.
There is no upper bound on the integer or the length of a factor.
-/
namespace DigitFactors
set_option maxHeartbeats 1800000

theorem digitsJoin {B : Nat} {x y : List Nat}
    (hx : digits B x) (hy : digits B y) : digits B (x ++ y) := by
  induction x with
  | nil => exact hy
  | cons a x ih =>
    obtain ⟨ha,hx⟩ := digitsCons hx
    intro b hb
    rcases List.mem_cons.mp hb with e | h
    · exact e.symm ▸ ha
    · exact ih hx b h

theorem readPositive {B : Nat} {w : List Nat} (hw : canonical B w) :
    0 < read B w := by
  obtain ⟨hd,a,t,rfl,ha⟩ := hw
  have hb := (digitsCons hd).1
  exact Nat.add_pos_left (Nat.mul_pos ha (Nat.pow_pos (by omega))) _

theorem expansion {B : Nat} (hB : 1 < B) (n : Nat) (hn : 0 < n) :
    ∃ w, canonical B w ∧ read B w = n := by
  induction n using Nat.strongInductionOn with
  | _ n ih =>
    by_cases h : n < B
    · exact ⟨[n],⟨by simpa [digits] using h,n,[],rfl,hn⟩,by simp [read]⟩
    have h0 : 0 < B := by omega
    have h1 : 0 < n/B := by
      rw [Nat.div_eq_sub_div h0 (by omega)]
      exact Nat.succ_pos _
    obtain ⟨w,hw,he⟩ := ih (n/B) (Nat.div_lt_self hn hB) h1
    refine ⟨w ++ [n%B],?_,?_⟩
    · obtain ⟨hd,a,u,rfl,ha⟩ := hw
      exact ⟨digitsJoin hd (by simpa [digits] using Nat.mod_lt n h0),
             a,u++[n%B],rfl,ha⟩
    · rw [readAppend,he]
      simpa [read,Nat.mul_comm] using Nat.div_add_mod n B

theorem fixedLengthInjective {B : Nat} (hB : 0 < B) {u v : List Nat}
    (hu : digits B u) (hv : digits B v)
    (hl : u.length = v.length) (he : read B u = read B v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have el : u.length = v.length := by simpa using hl
      have du := (digitsCons hu).2
      have dv := (digitsCons hv).2
      have su := small du
      have sv := small dv
      rw [read,read,el] at he
      rw [el] at su
      have ea := congrArg (fun x => x / B^v.length) he
      have hp : 0 < B^v.length := Nat.pow_pos hB
      dsimp at ea
      rw [Nat.mul_comm a,Nat.mul_comm b,Nat.mul_add_div hp,Nat.mul_add_div hp,
          Nat.div_eq_of_lt su,Nat.div_eq_of_lt sv,Nat.add_zero,Nat.add_zero] at ea
      subst b
      exact congrArg (List.cons a) (ih du dv el (Nat.add_left_cancel he))

theorem canonicalLength {B : Nat} (hB : 0 < B) {u v : List Nat}
    (hu : canonical B u) (hv : canonical B v)
    (he : read B u = read B v) : u.length ≤ v.length := by
  obtain ⟨_,a,t,rfl,ha⟩ := hu
  have h := small hv.1
  rw [← he,read] at h
  have e := Nat.le_mul_of_pos_left (B^t.length) ha
  rw [List.length_cons]
  by_cases hl : v.length ≤ t.length
  · have hp := Nat.pow_le_pow_right hB hl
    omega
  · omega

theorem canonicalUnique {B : Nat} (hB : 0 < B) {u v : List Nat}
    (hu : canonical B u) (hv : canonical B v)
    (he : read B u = read B v) : u = v :=
  fixedLengthInjective hB hu.1 hv.1
    (Nat.le_antisymm (canonicalLength hB hu hv he) (canonicalLength hB hv hu he.symm)) he

theorem removeLeading {B : Nat} {s : List Nat} (hd : digits B s) (hp : 0 < read B s) :
    ∃ u v, s = u ++ v ∧ canonical B v ∧ read B v = read B s := by
  induction s with
  | nil => simp [read] at hp
  | cons a s ih =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨u,v,he,hv,hr⟩ := ih (digitsCons hd).2 (by simpa [read] using hp)
      exact ⟨0::u,v,congrArg (List.cons 0) he,hv,by simpa [read] using hr⟩
    · exact ⟨[],a::s,rfl,⟨hd,a,s,rfl,Nat.pos_of_ne_zero ha⟩,rfl⟩

/-- Every positive integer whose canonical expansion occurs contiguously divides n. -/
def everyExpansionDivides (B n : Nat) (w : List Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∀ s : List Nat, canonical B s → read B s = m →
    (∃ l r : List Nat, w = l ++ s ++ r) → m ∣ n

theorem literalIff {B n : Nat} {w : List Nat} (hd : digits B w) (hn : read B w = n) :
    everyExpansionDivides B n w ↔ good B w := by
  subst n
  constructor
  · intro h l s r he hp
    have dd := hd
    rw [he] at dd
    have ds := (digitsSplit (digitsSplit dd).1).2
    obtain ⟨u,v,hs,hv,hr⟩ := removeLeading ds hp
    exact h _ hp v hv hr ⟨l++u,r,by rw [he,hs,List.append_assoc l u v]⟩
  · rintro h m hp s _ rfl ⟨l,r,he⟩
    exact h l s r he hp

end DigitFactors

namespace A383592
open DigitFactors

/-- An explicit statement for every positive integer with its unique representation. -/
theorem integerVersion (n : Nat) (hn : 0 < n) :
    ∃ w, canonical 10 w ∧ DigitFactors.read 10 w = n ∧
      (∀ v, canonical 10 v → DigitFactors.read 10 v = n → v = w) ∧
      (everyExpansionDivides 10 n w → weight w = 1 ∨ weight w = 2) := by
  obtain ⟨w,hw,he⟩ := expansion (by decide : 1 < 10) n hn
  exact ⟨w,hw,he,fun _ hv hvn => canonicalUnique (by decide) hv hw (hvn.trans he.symm),
         fun h => decimal w hw ((literalIff hw.1 he).mp h)⟩

end A383592

/-!
An arithmetic classification for two nonzero digits and a certified count
of the admissible parameter tuples at each decimal length.

-/
namespace A383592.Parameters
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Write N = (a 10^d + b) 10^t. -/
def value (a b d t : Nat) := (a*10^d+b)*10^t

/-- All nonzero substring values are among these three families. A substring
starting at zero has the same value as the substring with its initial
zeros removed. The first line contains only the first nonzero digit,
the second only the second, and the third contains both. -/
def substringDivisors (a b d t : Nat) : Prop :=
  (∀ i, i < d → a*10^i ∣ value a b d t) ∧
  (∀ i, i ≤ t → b*10^i ∣ value a b d t) ∧
  (∀ i, i ≤ t → (a*10^d+b)*10^i ∣ value a b d t)

def qualified (a b d t : Nat) : Prop :=
  b ∣ a*10^d ∧ a*10^(d-1) ∣ b*10^t

instance (a b d t : Nat) : Decidable (qualified a b d t) := by
  unfold qualified
  infer_instance

theorem twoDigitCriterion (a b d t : Nat) (hd : d > 0) :
    substringDivisors a b d t ↔ qualified a b d t := by
  have l : a*10^(d-1) ∣ a*10^d*10^t :=
    Nat.dvd_trans (Nat.mul_dvd_mul_left a (Nat.pow_dvd_pow _ (by omega)))
      (Nat.dvd_mul_right _ _)
  have left : a*10^(d-1) ∣ value a b d t ↔ a*10^(d-1) ∣ b*10^t := by
    rw [value,Nat.add_mul,← Nat.dvd_add_iff_right l]
  have right : b*10^t ∣ value a b d t ↔ b ∣ a*10^d := by
    rw [value,Nat.dvd_add_iff_left (Nat.dvd_refl b)]
    exact ⟨Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)),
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

theorem tailBound {a b d t : Nat} (ha : 0 < a) (hb : 0 < b)
    (hb' : b < 10) (h : qualified a b d t) : d ≤ t+1 := by
  have he := Nat.le_of_dvd (Nat.mul_pos hb (Nat.pow_pos (by decide))) h.2
  have hl := Nat.le_mul_of_pos_left (10^(d-1)) ha
  have hr := Nat.mul_lt_mul_of_pos_right hb' (Nat.pow_pos (n:=t) (by decide : 0<10))
  rw [Nat.mul_comm 10,← Nat.pow_succ] at hr
  by_cases hx : t+1 ≤ d-1
  · have hm := Nat.pow_le_pow_right (by decide : 0<10) hx
    omega
  · omega

theorem normalized {a b d t : Nat} (hd : 0 < d) (hl : d ≤ t+1) :
    qualified a b d t ↔ b ∣ a*10^d ∧ a ∣ b*10^(t+1-d) := by
  have eq : b*10^t = b*10^(t+1-d)*10^(d-1) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show t+1-d+(d-1)=t by omega]
  unfold qualified
  rw [eq]
  exact and_congr_right (fun _ =>
    ⟨Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)),
     fun hw => Nat.mul_dvd_mul_right hw _⟩)

theorem capExponent {a : Nat} (ha : 0 < a) (ha' : a < 10) (b i : Nat) :
    a ∣ b*10^i ↔ a ∣ b*10^(min i 3) := by
  by_cases h : i ≤ 3
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (show 3 ≤ i by omega)]
  constructor
  · intro hw
    obtain ⟨g,c,r,he,hr,hc,_⟩ := digitSplit ha ha'
    have hrd : r ∣ a := by rw [hr]; exact Nat.dvd_mul_left _ _
    obtain ⟨w,hw⟩ := cancelPowers hc (Nat.dvd_trans hrd hw)
    rw [hr,hw,show 10^3=1000 by decide,he]
    exact ⟨w*c,by ac_rfl⟩
  · intro hw
    exact Nat.dvd_trans hw (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega)))

/-- Sum f(1)+...+f(n), so the positive digits use n = 9. -/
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
def pairCount (d t : Nat) :=
  sumPos 9 fun a => sumPos 9 fun b =>
    if qualified a b d t then 1 else 0

/-- The sum counts all (a,b,d,t) with 1 ≤ a,b ≤ 9, d ≥ 1,
d+t+1 = n, and qualified a b d t. -/
def twoCount (n : Nat) :=
  sumPos (n-1) fun d => pairCount d (n-1-d)

/-- The nine single nonzero digit choices are included at positive lengths. -/
def count (n : Nat) := if n=0 then 0 else 9+twoCount n

theorem pairFixed {d e t s : Nat}
    (hd : 0 < d) (he : 0 < e)
    (hcap : min d 3 = min e 3)
    (hpos : d ≤ t+1 ↔ e ≤ s+1)
    (hrem : min (t+1-d) 3 = min (s+1-e) 3) :
    pairCount d t = pairCount e s := by
  apply sumCongr
  intro a ha ha'
  apply sumCongr
  intro b hb hb'
  have hx : qualified a b d t ↔ qualified a b e s := by
    by_cases h : d ≤ t+1
    · rw [normalized hd h, normalized he (hpos.mp h),
        capExponent hb (by omega) a d,capExponent hb (by omega) a e,
        capExponent ha (by omega) b (t+1-d),capExponent ha (by omega) b (s+1-e),
        hcap,hrem]
    · exact ⟨fun ht => False.elim (h (tailBound ha hb (by omega) ht)),
             fun hs => False.elim (h (hpos.mpr (tailBound ha hb (by omega) hs)))⟩
  simp only [hx]

theorem pairZero {d t : Nat} (h : t+1 < d) : pairCount d t = 0 := by
  have h1 : pairCount d t = (sumPos 9 fun _ => sumPos 9 fun _ => 0) := by
    apply sumCongr
    intro a ha _
    apply sumCongr
    intro b hb hb'
    have hn : ¬qualified a b d t := fun hw =>
      Nat.not_le_of_gt h (tailBound ha hb (by omega) hw)
    simp [hn]
  rw [h1]
  decide

private theorem shifted {m : Nat} {f g : Nat → Nat}
    (h1 : g 1 = f 1) (h2 : g 2 = f 2) (h3 : g 3 = 31)
    (hs : ∀ i, 3 ≤ i → i ≤ m+2 → g (i+1) = f i) :
    sumPos (m+3) g = sumPos (m+2) f + 31 := by
  induction m with
  | zero => simp [sumPos,h1,h2,h3]
  | succ m ih =>
    have h := ih (fun i hi hj => hs i hi (by omega))
    change sumPos ((m+3)+1) g = sumPos ((m+2)+1) f + 31
    change sumPos (m+3) g + g (m+3+1) = sumPos (m+2) f + f (m+3) + 31
    rw [h, hs (m+3) (by omega) (by omega)]
    omega

theorem twoStepHigh (n : Nat) (hn : n ≥ 7) :
    twoCount (n+2) = twoCount n + 31 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  let f := fun d => pairCount d (m+2-d)
  let g := fun d => pairCount d (m+4-d)
  have h1 : g 1 = f 1 := by
    apply pairFixed <;> omega
  have h2 : g 2 = f 2 := by
    apply pairFixed <;> omega
  have h3 : g 3 = 31 := by
    have hv : g 3 = pairCount 3 5 := by
      apply pairFixed <;> omega
    rw [hv]
    decide
  have hs : ∀ i, 3 ≤ i → i ≤ m+2 → g (i+1) = f i := by
    intro i hi hj
    apply pairFixed <;> omega
  have hm : g (m+4) = 0 := by
    apply pairZero
    omega
  change sumPos ((m+3)+1) g = sumPos (m+2) f + 31
  rw [sumPos,hm,Nat.add_zero,shifted h1 h2 h3 hs]

theorem countBase : count 0 = 0 ∧ count 1 = 9 ∧ count 2 = 23 ∧
    count 3 = 30 ∧ count 4 = 49 ∧ count 5 = 59 ∧ count 6 = 79 ∧
    count 7 = 90 ∧ count 8 = 110 := by
  decide

theorem countStep (n : Nat) (hn : n ≥ 5) :
    count (n+2) = count n + 31 := by
  by_cases h : n ≥ 7
  · simp [count,show n ≠ 0 by omega,twoStepHigh n h,Nat.add_assoc]
  have e : n=5 ∨ n=6 := by omega
  rcases e with rfl|rfl <;> decide

theorem countFormula (n : Nat) (hn : n ≥ 5) :
    count n = if n%2=0 then (31*n-28)/2 else (31*n-37)/2 := by
  induction n using Nat.strongInductionOn with
  | _ n ih =>
    by_cases h : n < 7
    · have e : n=5 ∨ n=6 := by omega
      rcases e with rfl|rfl <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [countStep m (by omega),ih m (by omega) (by omega)]
    split <;> split <;> omega

end A383592.Parameters

/-!
Certification for actual digit words.  The previous arithmetic tests here
become equivalent to divisibility by every nonempty, positive factor.
-/
namespace A383592.Parameters
open DigitFactors
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-- A word with two indicated nonzero digits and i zeros between them. -/
def two (a b i t : Nat) : List Nat := a :: (zeros i ++ b :: zeros t)

theorem twoValue (a b i t : Nat) :
    DigitFactors.read 10 (two a b i t) = value a b (i+1) t := by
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

private theorem onePrefix {i a : Nat} {s r : List Nat}
    (e : a :: zeros i = s ++ r) (hs : 0 < DigitFactors.read 10 s) :
    ∃ j, j ≤ i ∧ DigitFactors.read 10 s = a*10^j := by
  cases s with
  | nil => simp [DigitFactors.read] at hs
  | cons b s =>
    rw [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,ht⟩ := e
    obtain ⟨he,hl⟩ := zeroPrefix ht
    exact ⟨s.length,hl,by rw [he,DigitFactors.read,readZero,lenZero,Nat.add_zero]⟩

private theorem oneFactor {i a : Nat} {l s r : List Nat}
    (e : a :: zeros i = l ++ s ++ r) (hs : 0 < DigitFactors.read 10 s) :
    ∃ j, j ≤ i ∧ DigitFactors.read 10 s = a*10^j := by
  cases l with
  | nil => exact onePrefix e hs
  | cons b l =>
    rw [List.cons_append,List.cons_append,List.cons.injEq] at e
    have hw := congrArg weight e.2
    rw [wtZero,wtAppend,wtAppend] at hw
    have he := zeroWord (s:=s) (by omega)
    rw [he,readZero] at hs
    contradiction

theorem goodOne (a i : Nat) : good 10 (a :: zeros i) := by
  intro l s r e hs
  obtain ⟨j,hj,he⟩ := oneFactor e hs
  rw [he,DigitFactors.read,readZero,lenZero,Nat.add_zero]
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ hj)

private theorem skipZeros {i : Nat} {w l s r : List Nat}
    (e : zeros i ++ w = l ++ s ++ r) (hs : 0 < DigitFactors.read 10 s) :
    ∃ u v, w = u ++ v ++ r ∧ DigitFactors.read 10 s = DigitFactors.read 10 v := by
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

theorem threeQualified (a b i t : Nat) (ha : 0<a) (hb : 0<b)
    (h : three 10 (two a b i t)) : qualified a b (i+1) t := by
  obtain ⟨h1',_,h2'⟩ := h a b i _ ha hb rfl
  rw [twoValue] at h1' h2'
  rw [DigitFactors.read,readZero,lenZero,Nat.add_zero] at h2'
  have hd := Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide : 0 < 10)) h2'
  refine ⟨(Nat.dvd_add_iff_left (Nat.dvd_refl b)).mpr hd,?_⟩
  rw [value,Nat.add_mul] at h1'
  exact (Nat.dvd_add_iff_right (Nat.dvd_trans
    (Nat.mul_dvd_mul_left a (Nat.pow_dvd_pow 10 (Nat.le_succ i)))
    (Nat.dvd_mul_right _ _))).mpr h1'

theorem goodTwo (a b i t : Nat) (ha : 0 < a) (hb : 0 < b) :
    good 10 (two a b i t) ↔ qualified a b (i+1) t := by
  constructor
  · exact fun h => threeQualified a b i t ha hb (edgesThree (by decide) (goodEdges h))
  · intro h l s r e hs
    have hg := (twoDigitCriterion a b (i+1) t (by omega)).mpr h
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
            change DigitFactors.read 10 (two a b i v.length) ∣ _
            rw [twoValue]
            exact hg.2.2 _ hl
    | cons c l =>
      simp only [two,List.cons_append,List.cons.injEq] at e
      obtain ⟨u,v,ev,hs'⟩ := skipZeros e.2 hs
      obtain ⟨j,hj,he⟩ := oneFactor ev (hs' ▸ hs)
      rw [hs',he]
      exact hg.2.1 _ hj

theorem patternsOfThree (w : List Nat) (hc : canonical 10 w) (h : three 10 w) :
    (∃ a t, 0 < a ∧ a < 10 ∧ w = a :: zeros t) ∨
    (∃ a b i t, 0 < a ∧ a < 10 ∧ 0 < b ∧ b < 10 ∧
       w = two a b i t ∧ qualified a b (i+1) t) := by
  have hw := threeWeight w hc h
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
  · apply threeQualified a b i u.length ha hb
    exact (congrArg (fun s => three 10 (a :: (zeros i ++ b :: s))) he).mp h

theorem classify (w : List Nat) (hc : canonical 10 w) :
    good 10 w ↔
    (∃ a t, 0 < a ∧ a < 10 ∧ w = a :: zeros t) ∨
    (∃ a b i t, 0 < a ∧ a < 10 ∧ 0 < b ∧ b < 10 ∧
       w = two a b i t ∧ qualified a b (i+1) t) := by
  constructor
  · exact fun h => patternsOfThree _ hc (edgesThree (by decide) (goodEdges h))
  · rintro (⟨a,t,_,_,rfl⟩|⟨a,b,i,t,ha,_,hb,_,rfl,h⟩)
    · exact goodOne a t
    · exact (goodTwo a b i t ha hb).mpr h

theorem goodIffThree (w : List Nat) (hc : canonical 10 w) :
    good 10 w ↔ three 10 w :=
  ⟨fun h => edgesThree (by decide) (goodEdges h),
   fun h => (classify _ hc).mpr (patternsOfThree _ hc h)⟩

/-- For any location of the second nonzero digit, just three explicit tests suffice. -/
theorem threeTests (a b i : Nat) (v : List Nat) (ha : 0<a) (hb : 0<b)
    (hc : canonical 10 (a::(zeros i ++ b::v))) :
    good 10 (a::(zeros i ++ b::v)) ↔
      tests 10 a b i v (DigitFactors.read 10 (a::(zeros i ++ b::v))) :=
  (goodIffThree _ hc).trans (threeAt ha hb)

theorem goodIffEdges (w : List Nat) (hc : canonical 10 w) :
    good 10 w ↔ edges 10 w :=
  ⟨goodEdges,fun h => (goodIffThree _ hc).mpr (edgesThree (by decide) h)⟩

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

private theorem zerosDigit (t : Nat) : digits 10 (zeros t) := by
  induction t with
  | zero => simp [digits,zeros]
  | succ t ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · decide
    · exact ih a h

theorem oneCanonical {a t : Nat} (ha : 0 < a) (ha' : a < 10) :
    canonical 10 (a :: zeros t) := by
  refine ⟨?_,a,zeros t,rfl,ha⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ha'
  · exact zerosDigit t x h

theorem twoCanonical {a b i t : Nat} (ha : 0 < a) (ha' : a < 10)
    (hb' : b < 10) : canonical 10 (two a b i t) := by
  refine ⟨?_,a,_,rfl,ha⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ha'
  induction i with
  | zero =>
    rcases List.mem_cons.mp h with rfl|h3
    · exact hb'
    · exact zerosDigit t x h3
  | succ i ih =>
    rcases List.mem_cons.mp h with rfl|h3
    · decide
    · exact ih (List.mem_cons.mpr (Or.inr h3)) h3

end A383592.Parameters

/-!
An explicit list with no repetitions certifies a finite cardinality.
This avoids any assumption about the number of encodings of an integer.
-/
namespace Enumeration
variable {α β : Type}
set_option maxHeartbeats 300000

inductive distinct : List α → Prop where
  | nil : distinct []
  | cons {a : α} {l : List α} : a ∉ l → distinct l → distinct (a :: l)

@[simp] theorem distinctCons {a : α} {l : List α} :
    distinct (a :: l) ↔ a ∉ l ∧ distinct l := by
  constructor
  · intro h; cases h with | cons h1 h2 => exact ⟨h1,h2⟩
  · exact fun h => .cons h.1 h.2

@[simp] theorem distinctEmpty : distinct ([] : List α) := .nil

theorem memAppend {a : α} {p q : List α} : a ∈ p ++ q ↔ a ∈ p ∨ a ∈ q := by
  induction p with
  | nil => simp
  | cons b p ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem distinctAppend {p q : List α} (hp : distinct p) (hq : distinct q)
    (hd : ∀ a, a ∈ p → a ∈ q → False) : distinct (p ++ q) := by
  induction p with
  | nil => exact hq
  | cons a p ih =>
    rw [List.cons_append,distinctCons]
    rw [distinctCons] at hp
    refine ⟨fun he => ?_,ih hp.2 (fun b hb => hd b (List.mem_cons.mpr (Or.inr hb)))⟩
    rcases memAppend.mp he with h|h
    · exact hp.1 h
    · exact hd a (by simp) h

theorem distinctMap {p : List α} {f : α → β} (hp : distinct p)
    (hf : ∀ a, a ∈ p → ∀ b, b ∈ p → f a = f b → a = b) : distinct (p.map f) := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    rw [List.map_cons,distinctCons]
    rw [distinctCons] at hp
    refine ⟨?_,ih hp.2 (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy]))⟩
    intro h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    exact hp.1 ((hf b (by simp [hb]) a (by simp) he) ▸ hb)

def blocks : Nat → (Nat → List α) → List α
  | 0, _ => []
  | n+1, f => blocks n f ++ f (n+1)

theorem memBlocks {n : Nat} {f : Nat → List α} {a : α} :
    a ∈ blocks n f ↔ ∃ i, 0 < i ∧ i ≤ n ∧ a ∈ f i := by
  induction n with
  | zero =>
    constructor
    · simp [blocks]
    · rintro ⟨i,hi,hj,_⟩
      omega
  | succ n ih =>
    rw [blocks,memAppend,ih]
    constructor
    · rintro (⟨i,h,h',hm⟩|hm)
      · exact ⟨i,h,by omega,hm⟩
      · exact ⟨n+1,by omega,by omega,hm⟩
    · rintro ⟨i,h,h',hm⟩
      by_cases e : i = n+1
      · exact Or.inr (e ▸ hm)
      · exact Or.inl ⟨i,h,by omega,hm⟩

theorem distinctBlocks {n : Nat} {f : Nat → List α}
    (hs : ∀ i, 0 < i → i ≤ n → distinct (f i))
    (hd : ∀ i j, 0 < i → i < j → j ≤ n → ∀ a, a ∈ f i → a ∈ f j → False) :
    distinct (blocks n f) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [blocks]
    refine distinctAppend
      (ih (fun i hi hj => hs i hi (by omega))
        (fun i j hi hj hk => hd i j hi hj (by omega)))
      (hs _ (by omega) (by omega)) ?_
    intro a h h'
    obtain ⟨i,hi,hj,hm⟩ := memBlocks.mp h
    exact hd i (n+1) hi (by omega) (by omega) a hm h'

open A383592.Parameters
theorem lenBlocks {n : Nat} {f : Nat → List α} :
    (blocks n f).length = sumPos n (fun i => (f i).length) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [blocks,List.length_append,ih,sumPos]

/-- A concrete finite enumeration with no duplicates. -/
def hasSize (P : α → Prop) (k : Nat) : Prop :=
  ∃ l : List α, distinct l ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = k

end Enumeration

namespace A383592.Cardinality
open DigitFactors A383592.Parameters Enumeration
set_option maxHeartbeats 310000
set_option maxRecDepth 4096

def singles (t : Nat) := blocks 9 (fun a => [a :: zeros t])

def entries (a d t : Nat) := blocks 9 (fun b =>
  if qualified a b d t then [two a b (d-1) t] else [])

def pairs (d t : Nat) := blocks 9 (fun a => entries a d t)
def doubles (n : Nat) := blocks (n-1) (fun d => pairs d (n-1-d))

def words (n : Nat) : List (List Nat) :=
  if n=0 then [] else singles (n-1) ++ doubles n

theorem memSingles {w : List Nat} {t : Nat} :
    w ∈ singles t ↔ ∃ a, 0<a ∧ a≤9 ∧ w = a :: zeros t := by
  simp [singles,memBlocks]

theorem memEntry {w : List Nat} {a b d t : Nat} :
    w ∈ (if qualified a b d t then [two a b (d-1) t] else []) ↔
      w = two a b (d-1) t ∧ qualified a b d t := by
  by_cases h : qualified a b d t <;> simp [h]

theorem memEntries {w : List Nat} {a d t : Nat} :
    w ∈ entries a d t ↔ ∃ b, 0<b ∧ b≤9 ∧ w = two a b (d-1) t ∧ qualified a b d t := by
  simp only [entries,memBlocks,memEntry]

theorem memPairs {w : List Nat} {d t : Nat} :
    w ∈ pairs d t ↔ ∃ a, 0<a ∧ a≤9 ∧ ∃ b, 0<b ∧ b≤9 ∧
      w = two a b (d-1) t ∧ qualified a b d t := by
  simp only [pairs,memBlocks,memEntries]

theorem lenWords (n : Nat) : (words n).length = count n := by
  by_cases h : n=0
  · simp [words,count,h]
  rw [words,if_neg h,count,if_neg h,List.length_append]
  have hs : (singles (n-1)).length = 9 := by simp [singles,lenBlocks,sumPos]
  rw [hs,doubles,lenBlocks,twoCount]
  apply congrArg (Nat.add 9)
  apply sumCongr
  intro d _ _
  rw [pairs,lenBlocks,pairCount]
  apply sumCongr
  intro a _ _
  rw [entries,lenBlocks]
  apply sumCongr
  intro b _ _
  split <;> rfl

theorem distinctPairs (d t : Nat) : distinct (pairs d t) := by
  refine distinctBlocks (n:=9) (f:=fun a => entries a d t) ?_ ?_
  · intro a _ _
    refine distinctBlocks (n:=9) (f:=fun b => if qualified a b d t then [two a b (d-1) t] else []) ?_ ?_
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

theorem distinctWords (n : Nat) : distinct (words n) := by
  rw [words]
  split
  · exact .nil
  refine distinctAppend (p:=singles (n-1)) (q:=doubles n) ?_ ?_ ?_
  · refine distinctBlocks (n:=9) (f:=fun a => [a :: zeros (n-1)]) ?_ ?_
    · intro a _ _
      simp
    · intro i j _ hj _ w h h'
      simp at h h'
      have hf := (oneInj (h.symm.trans h')).1
      omega
  · refine distinctBlocks (n:=n-1) (f:=fun d => pairs d (n-1-d)) ?_ ?_
    · intro i _ _
      exact distinctPairs _ _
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

theorem memWords {n : Nat} {w : List Nat} :
    w ∈ words n ↔ canonical 10 w ∧ w.length = n ∧ good 10 w := by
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
      exact ⟨oneCanonical ha (by omega),by rw [List.length_cons,lenZero]; omega,goodOne _ _⟩
    · obtain ⟨d,hd,hd',hm⟩ := memBlocks.mp h2
      obtain ⟨a,ha,ha',b,hb,hb',rfl,hq⟩ := memPairs.mp hm
      refine ⟨twoCanonical ha (by omega) (by omega),by rw [twoLength]; omega,?_⟩
      apply (goodTwo _ _ _ _ ha hb).mpr
      rwa [Nat.sub_add_cancel hd]
  · rintro ⟨hc,hl,hg⟩
    rcases (classify _ hc).mp hg with ⟨a,ha0,ha,ha',rfl⟩|⟨a,b,i,t,ha,ha',hb,hb',rfl,hq⟩
    · rw [List.length_cons,lenZero] at hl
      exact Or.inl (memSingles.mpr ⟨a,ha,by omega,by rw [show n-1=ha0 by omega]⟩)
    · rw [twoLength] at hl
      refine Or.inr (memBlocks.mpr ⟨i+1,by omega,by omega,?_⟩)
      rw [show n-1-(i+1)=t by omega]
      exact memPairs.mpr ⟨a,ha,by omega,b,hb,by omega,rfl,hq⟩

/-- The literal OEIS membership condition and the length of its decimal expansion. -/
def memberAt (n m : Nat) : Prop :=
  0 < m ∧ ∃ w, canonical 10 w ∧ w.length = n ∧ DigitFactors.read 10 w = m ∧
    everyExpansionDivides 10 m w

theorem exactCount (n : Nat) : hasSize (memberAt n) (count n) := by
  refine ⟨(words n).map (DigitFactors.read 10),?_,?_,by rw [List.length_map,lenWords]⟩
  · apply distinctMap (distinctWords n)
    intro a ha b hb he
    exact canonicalUnique (by decide) (memWords.mp ha).1 (memWords.mp hb).1 he
  · intro m
    rw [List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hc,hl,hg⟩ := memWords.mp hw
      exact ⟨readPositive hc,w,hc,hl,rfl,(literalIff hc.1 rfl).mpr hg⟩
    · rintro ⟨_,w,hc,hl,he,hg⟩
      exact ⟨w,memWords.mpr ⟨hc,hl,(literalIff hc.1 he).mp hg⟩,he⟩

theorem closedForm (n : Nat) (hn : 5 ≤ n) :
    hasSize (memberAt n) (if n%2=0 then (31*n-28)/2 else (31*n-37)/2) := by
  rw [← countFormula n hn]
  exact exactCount n

end A383592.Cardinality

#print axioms A383592.noThree
#print axioms DigitFactors.expansion
#print axioms DigitFactors.canonicalUnique
#print axioms DigitFactors.literalIff
#print axioms A383592.decimal
#print axioms A383592.integerVersion
#print axioms A383592.Parameters.threeTests
#print axioms A383592.Parameters.goodIffEdges
#print axioms A383592.Parameters.classify
#print axioms A383592.Parameters.countBase
#print axioms A383592.Parameters.countStep
#print axioms A383592.Cardinality.exactCount
#print axioms A383592.Cardinality.closedForm
