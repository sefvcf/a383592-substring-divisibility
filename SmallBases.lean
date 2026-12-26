import Arithmetic
/-!
# A finite arithmetic sieve, the base-six classification and sharp limits on the three tests

Every exceptional base-six integer is 195 * 6^t with t ≥ 5, i.e. the
digit word 523 followed by at least five zeros. Its contribution is one
additional integer at each length n ≥ 8 and none at shorter lengths.
The three specified substring tests suffice for 2 ≤ B ≤ 13 but fail at B=14.
-/

namespace DigitFactors
/-- Arithmetic information about the actual value, retained when forming the cut. -/
theorem cutWithValue {B : Nat} {w : List Nat} (hc : canonical B w) (goodw : three B w)
    (h3 : 2 < weight w) :
    ∃ a b d k y t, Cut B a b d k y t ∧ read B w = ((a*B^d+b)*B^k+y)*B^t := by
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
  refine ⟨a,b,i+1,k,y,t,⟨ha,ha',hb,hb',by omega,hk,hy,hy',hz,?_,?_,?_⟩,hvv⟩
  · have h := (goodw a b i _ ha hb rfl).1
    rw [hvv] at h
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) h
  · have h := (goodw a b i _ ha hb rfl).2.1
    rwa [hvv] at h
  · have h := (goodw a b i _ ha hb rfl).2.2
    rw [hvv] at h
    rw [← hs]
    exact h

end DigitFactors


namespace A383592.Sieve
open DigitFactors BaseCount
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

def allUpTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f (n+1) && allUpTo n f

theorem allUpTo_spec {n x : Nat} {f : Nat → Bool}
    (h : allUpTo n f = true) (hx : 0 < x) (hh : x ≤ n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allUpTo,Bool.and_eq_true] at h
    by_cases e : x=n+1
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)



abbrev Rule := Nat → Nat → Nat → Nat → Nat → Bool

/-- Enumerate the small multiples of the part of the prefix coprime to B. -/
def screen (B m : Nat) (accept : Rule) : Bool :=
  allUpTo (B-1) fun a => allUpTo (B-1) fun b => allUpTo (m-1) fun d =>
    if 2^d ≤ b then
      let A := a*B^d
      let R := residue B (m*m) (A+b)
      allUpTo (A/((b+1)*R)) fun j =>
        let h := R*j
        let z := (A-h)/b
        if 0<h ∧ h<z ∧ A=b*z+h ∧ z ∣ h*B^(m*m) then accept a b d z h else true
    else true

/-- If the screen succeeds, every possible exceptional cut satisfies the
user-specified rule. No bound on k or t is assumed. -/
theorem sound {B m a b d k y t : Nat} {accept : Rule}
    (c : Cut B a b d k y t) (hm : B ≤ 2^m) (pass : screen B m accept = true) :
    ∃ z h, 0<h ∧ h<z ∧ z*y=h*B^k ∧ accept a b d z h = true := by
  have ha := c.ha
  have ha' := c.ha'
  have hb := c.hb
  have hb' := c.hb'
  have hd := c.hd
  have hB := Nat.lt_trans ha ha'
  obtain ⟨z,h,hh,hl,he,hy,hp⟩ := Bounds.isolate c
  have hbd := (Bounds.bothGaps c).1
  have hd' : d<m := by
    by_cases e : m≤d
    · have ht := Nat.pow_le_pow_right (by decide : 0<2) e
      omega
    omega
  have hP : a*B^d+b < 2^(m*m+1) := by
    have bb : b < B^d := Nat.lt_of_lt_of_le hb' (by
      simpa using (Nat.pow_le_pow_right hB (show 1 ≤ d from hd)))
    calc
      _ < (a+1)*B^d := by rw [Nat.add_mul,Nat.one_mul];omega
      _ ≤ B*B^d := Nat.mul_le_mul_right _ ha'
      _ = B^(d+1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ (2^m)^(d+1) := Nat.pow_le_pow_left hm _
      _ ≤ (2^m)^m := Nat.pow_le_pow_right (Nat.two_pow_pos m) hd'
      _ ≤ 2^(m*m+1) := by rw [← Nat.pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have bz : z ≤ b*z := Nat.le_mul_of_pos_left _ hb
  have hp0 := Nat.add_pos_right (a*B^d) hb
  have hz : 0<z := by omega
  have hzdiv : z ∣ h*B^k := ⟨y,hy.symm⟩
  have hz' : z ∣ h*B^(m*m) := squeeze hz (by omega) hzdiv
  let R := residue B (m*m) (a*B^d+b)
  have hR : 0<R := (residueBounds hp0 B (m*m)).1
  have hRh : R ∣ h := (residueDvd hp0 B (m*m) h).mp (squeeze hp0 hP hp)
  obtain ⟨j,hj⟩ := hRh
  have hj0 : 0<j := by
    by_cases e : j=0
    · rw [e,Nat.mul_zero] at hj;omega
    omega
  have hj' : j ≤ a*B^d/((b+1)*R) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hR)).mpr
    have hl' := Nat.mul_lt_mul_of_pos_left hl hb
    have hmul : j*((b+1)*R)=(b+1)*(R*j) := by ac_rfl
    rw [hmul,← hj,Nat.add_mul,Nat.one_mul]
    omega
  have hhq : (a*B^d-h)/b = z := by
    rw [he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hb]
  unfold screen at pass
  have hcase := allUpTo_spec (allUpTo_spec (allUpTo_spec pass ha (by omega)) hb (by omega))
    hd (by omega)
  simp only [if_pos hbd] at hcase
  have hit := allUpTo_spec hcase hj0 hj'
  change (if 0<R*j ∧ R*j<(a*B^d-R*j)/b ∧ a*B^d=b*((a*B^d-R*j)/b)+R*j ∧
      (a*B^d-R*j)/b ∣ R*j*B^(m*m) then accept a b d ((a*B^d-R*j)/b) (R*j)
      else true) = true at hit
  rw [← hj,hhq,if_pos ⟨hh,hl,he,hz'⟩] at hit
  exact ⟨z,h,hh,hl,hy,hit⟩

def oneRow (p q : Nat) : Rule := fun a b d z h =>
  decide (a=p ∧ b=2 ∧ d=1 ∧ z=12 ∧ h=q)

theorem screenSix : screen 6 3 (oneRow 5 6) = true := by decide
theorem screenTen : screen 10 4 (oneRow 3 6) = true := by decide
theorem screenTwelve : screen 12 4 (fun _ _ _ _ _ => false) = true := by decide

theorem noTwelve {a b d k y t : Nat} (c : Cut 12 a b d k y t) : False := by
  obtain ⟨_,_,_,_,_,hit⟩ := sound c (by decide) screenTwelve
  contradiction

/-- A second arithmetic argument for the decimal case, independent of
the particular 2-or-5 choice and 486 cases in A383592.noThree. -/
theorem noTen {a b d k y t : Nat} (c : Cut 10 a b d k y t) : False := by
  obtain ⟨z,h,_,_,hy,hit⟩ := sound c (by decide) screenTen
  unfold oneRow at hit
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := of_decide_eq_true hit
  have hk := c.hk
  have hz := c.hz
  have ek : k=1 := by
    by_cases h2 : 2 ≤ k
    · obtain ⟨l,he⟩ := Nat.pow_dvd_pow 10 h2
      rw [he] at hy
      have h10 : 10 ∣ y := ⟨5*l,by omega⟩
      rw [Nat.dvd_iff_mod_eq_zero] at h10
      exact False.elim (hz h10)
    omega
  subst k
  have ey : y=5 := by omega
  subst y
  have bad : 3 ∣ 325*10^1 := squeeze (by decide) (by decide) c.hA
  exact absurd bad (by decide)

end A383592.Sieve

namespace A383592.Six
open DigitFactors A383592.FiniteWords A383592.AllBases Enumeration
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem uniqueCut {a b d k y t : Nat} (c : Cut 6 a b d k y t) :
    a=5 ∧ b=2 ∧ d=1 ∧ k=1 ∧ y=3 ∧ 5 ≤ t := by
  obtain ⟨z,h,_,_,hy,hit⟩ := Sieve.sound c (by decide) Sieve.screenSix
  unfold Sieve.oneRow at hit
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := of_decide_eq_true hit
  have hk := c.hk
  have eqk : k=1 := by
    by_cases h2 : 2 ≤ k
    · have h3 := c.hz
      have hv : 6^3 ∣ 6*6^k := by
        rw [Nat.mul_comm,← Nat.pow_succ]
        exact Nat.pow_dvd_pow _ (by omega)
      rw [← hy,Nat.dvd_iff_mod_eq_zero] at hv
      omega
    omega
  subst k
  have ey : y=3 := by omega
  subst y
  have ht : 5 ≤ t := by
    have hdv : 32 ∣ 195*6^t := c.hP
    by_cases h4 : t ≤ 4
    · have hh' := Nat.dvd_trans hdv (Nat.mul_dvd_mul_left 195 (Nat.pow_dvd_pow 6 h4))
      exact absurd hh' (by decide)
    omega
  exact ⟨rfl,rfl,rfl,rfl,rfl,ht⟩


def special (s : Nat) : List Nat := [5,2,3,0,0,0,0,0] ++ zeros s

theorem specialFacts (s : Nat) :
    canonical 6 (special s) ∧ good 6 (special s) ∧ weight (special s) = 3 ∧
    (special s).length = 8+s ∧ DigitFactors.read 6 (special s) = 195*6^(5+s) := by
  obtain ⟨hc,hw,hg,_⟩ := sixExample
  refine ⟨Families.repeated (by decide) hc s,Padding.goodAppendZeros hg s,?_,?_,?_⟩
  · rw [special,wtAppend,wtZero,Nat.add_zero,hw]
  · simp [special]; omega
  · rw [special,readAppend,lenZero,readZero,Nat.add_zero,Nat.pow_add,← Nat.mul_assoc]
    rfl

theorem only {w : List Nat} (hc : canonical 6 w) (ht : three 6 w) (hw : 2 < weight w) :
    ∃ s, w=special s := by
  obtain ⟨a,b,d,k,y,t,cut,he⟩ := cutWithValue hc ht hw
  obtain ⟨rfl,rfl,rfl,rfl,rfl,hl⟩ := uniqueCut cut
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨hc',_,_,_,he'⟩ := specialFacts s
  refine ⟨s,canonicalUnique (by decide) hc hc' ?_⟩
  rw [he,he']

theorem exceptionalIff {w : List Nat} (hc : canonical 6 w) :
    (good 6 w ∧ 2 < weight w) ↔ ∃ s, w=special s := by
  constructor
  · rintro ⟨hg,hw⟩
    exact only hc (edgesThree (by decide) (goodEdges hg)) hw
  · rintro ⟨s,rfl⟩
    obtain ⟨_,hg,hw,_⟩ := specialFacts s
    exact ⟨hg,by omega⟩

theorem memSix {n : Nat} {w : List Nat} :
    w ∈ exceptions 6 n ↔ 8 ≤ n ∧ w=special (n-8) := by
  rw [memExceptions]
  constructor
  · rintro ⟨hc,hl,hg,hw⟩
    obtain ⟨s,rfl⟩ := (exceptionalIff hc).mp ⟨hg,hw⟩
    rw [(specialFacts s).2.2.2.1] at hl
    exact ⟨by omega,by rw [show n-8=s by omega]⟩
  · rintro ⟨hn,rfl⟩
    obtain ⟨hc,hg,hw,hl,_⟩ := specialFacts (n-8)
    exact ⟨hc,by omega,hg,by omega⟩

theorem extraCount (n : Nat) : extra 6 n = if 8 ≤ n then 1 else 0 := by
  unfold extra
  by_cases h : 8 ≤ n
  · rw [if_pos h]
    have hd : distinct [special (n-8)] := .cons (by simp) .nil
    exact equalLengths (excDistinct 6 n) hd (by intro w; simp [memSix,h])
  · rw [if_neg h]
    exact equalLengths (excDistinct 6 n) (show distinct ([] : List (List Nat)) from .nil)
      (by intro w; simp [memSix,h])

private theorem increment (n : Nat) (hn : 3 ≤ n) :
    BaseCardinality.count 6 (n+2) = BaseCardinality.count 6 n + 17 := by
  by_cases h : n = 3
  · subst n; decide
  have hK : BaseCount.stepConstant 6 = 17 := by
    rw [BaseCount.constantEq (by decide : 2 ≤ 6) (by decide : 0<2) (by decide)]
    decide
  rw [BaseCardinality.countStep (by decide : 2 ≤ 6) (by decide : 0 < 2) (by decide)
    n (by omega),hK]

private theorem few (n : Nat) (hn : 3 ≤ n) :
    BaseCardinality.count 6 n = if n%2=0 then (17*n-10)/2 else (17*n-15)/2 := by
  induction n using Nat.strongInductionOn with
  | _ n ih =>
    by_cases h : n < 5
    · have he : n=3 ∨ n=4 := by omega
      rcases he with rfl|rfl <;> decide
    obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
    rw [increment m (by omega),ih m (by omega) (by omega)]
    split <;> split <;> omega

def formula (n : Nat) : Nat :=
  if n=0 then 0 else if n=1 then 5 else if n=2 then 13
  else (if n%2=0 then (17*n-10)/2 else (17*n-15)/2) + (if 8 ≤ n then 1 else 0)

theorem totalSix (n : Nat) : total 6 n = formula n := by
  rw [total,extraCount,formula]
  by_cases h : 3 ≤ n
  · rw [few n h, if_neg (by omega : ¬ n=0),if_neg (by omega : ¬ n=1),
      if_neg (by omega : ¬ n=2)]
  have hh : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hh with rfl|rfl|rfl <;> decide

theorem countSix (k : Nat) :
    hasSize (fun x : Nat => 6^k ≤ x ∧ x < 6^(k+1) ∧
       ∀ i j : Nat, 0 < x / 6^i % 6^j → x / 6^i % 6^j ∣ x) (formula (k+1)) := by
  rw [← totalSix]
  exact Arithmetic.exactArithmetic (by decide) k

/-- A classification entirely in terms of arithmetic intervals and divisibility. -/
theorem classification (n : Nat) (hn : 0<n) :
    (∀ i j : Nat, 0 < n / 6^i % 6^j → n / 6^i % 6^j ∣ n) ↔
      (∃ a t : Nat, 1 ≤ a ∧ a ≤ 5 ∧ n=a*6^t) ∨
      (∃ a b d t : Nat, 1 ≤ a ∧ a ≤ 5 ∧ 1 ≤ b ∧ b ≤ 5 ∧ 1 ≤ d ∧
        n=(a*6^d+b)*6^t ∧ b ∣ a*6^d ∧ a*6^(d-1) ∣ b*6^t) ∨
      (∃ t : Nat, 5 ≤ t ∧ n=195*6^t) := by
  change Arithmetic.blockTest 6 n ↔ _
  constructor
  · intro h
    obtain ⟨w,hc,he⟩ := expansion (by decide : 1<6) n hn
    rw [← he] at h
    have hg := (Arithmetic.blockIff (by decide : 0<6) hc.1).mp h
    by_cases hx : 2 < weight w
    · obtain ⟨s,rfl⟩ := (exceptionalIff hc).mp ⟨hg,hx⟩
      exact Or.inr (Or.inr ⟨5+s,by omega,he.symm.trans (specialFacts s).2.2.2.2⟩)
    rcases (BaseCount.classify w hc (by omega)).mp hg with
      ⟨a,t,ha,ha',rfl⟩|⟨a,b,i,t,ha,ha',hb,hb',rfl,hq⟩
    · refine Or.inl ⟨a,t,ha,by omega,?_⟩
      simpa [DigitFactors.read] using he.symm
    · refine Or.inr (Or.inl ⟨a,b,i+1,t,ha,by omega,hb,by omega,by omega,?_,hq⟩)
      rw [BaseCount.twoValue] at he
      exact he.symm
  · rintro (⟨a,t,ha,ha',rfl⟩|⟨a,b,d,t,ha,ha',hb,hb',hd,rfl,hq⟩|⟨t,ht,rfl⟩)
    · have hc := BaseCount.oneCanonical (B:=6) (t:=t) ha (by omega)
      have he := (Arithmetic.blockIff (by decide : 0<6) hc.1).mpr (BaseCount.goodOne 6 a t)
      simpa [DigitFactors.read] using he
    · cases d with
      | zero => omega
      | succ i =>
        have hc := BaseCount.twoCanonical (B:=6) (b:=b) (i:=i) (t:=t) ha (by omega) (by omega)
        have he := (Arithmetic.blockIff (by decide : 0<6) hc.1).mpr
          ((BaseCount.goodTwo 6 a b i t (by decide) ha hb).mpr hq)
        rw [BaseCount.twoValue] at he
        exact he
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨hc,hg,_,_,he⟩ := specialFacts s
      rw [← he]
      exact (Arithmetic.blockIff (by decide) hc.1).mpr hg

/-- In base six the three tests still suffice, including the exceptional family. -/
theorem goodIffThree (w : List Nat) (hc : canonical 6 w) :
    good 6 w ↔ three 6 w := by
  refine ⟨fun hg => edgesThree (by decide) (goodEdges hg),?_⟩
  intro ht
  by_cases hh : 2 < weight w
  · obtain ⟨s,rfl⟩ := only hc ht hh
    exact (specialFacts s).2.1
  have hw : weight w = 1 ∨ weight w = 2 := by
    have hp : 0 < weight w := by
      obtain ⟨_,a,v,rfl,ha⟩ := hc
      rw [weight,if_neg (by omega : a≠0)]
      omega
    omega
  apply (BaseCount.classify _ hc (by omega)).mpr
  obtain ⟨hd,a,v,rfl,ha⟩ := hc
  obtain ⟨ha',hv⟩ := digitsCons hd
  rw [weight, if_neg (Nat.ne_of_gt ha)] at hw
  have nilZeros : ∀ s : List Nat, weight s=0 → s = zeros s.length := by
    intro s h
    induction s with
    | nil => rfl
    | cons x s ih =>
      by_cases hx : x=0
      · subst x
        exact congrArg (List.cons 0) (ih (by simpa [weight] using h))
      · simp [weight,hx] at h;omega
  rcases hw with h1|h2
  · exact Or.inl ⟨a,v.length,ha,ha',congrArg (List.cons a) (nilZeros v (by omega))⟩
  obtain ⟨i,b,u,rfl,hb⟩ := getSecond (w:=v) (by omega)
  obtain ⟨hb',_⟩ := digitsCons (digitsSplit hv).2
  rw [wtAppend,wtZero,weight,if_neg (Nat.ne_of_gt hb)] at h2
  have hu := nilZeros u (by omega)
  refine Or.inr ⟨a,b,i,u.length,ha,ha',hb,hb',?_,?_⟩
  · unfold BaseCount.two
    exact congrArg (fun v => a :: (zeros i ++ b::v)) hu
  · apply PrimePower.threeQualified _ _ _ _ _ (by decide) ha hb
    unfold BaseCount.two
    rw [← hu]
    exact ht

theorem threeTests (a b i : Nat) (v : List Nat) (ha : 0<a) (hb : 0<b)
    (hc : canonical 6 (a::(zeros i ++ b::v))) :
    good 6 (a::(zeros i ++ b::v)) ↔
      tests 6 a b i v (DigitFactors.read 6 (a::(zeros i ++ b::v))) :=
  (goodIffThree _ hc).trans (threeAt ha hb)

end A383592.Six


namespace A383592.TestBoundary
open DigitFactors Sieve
set_option maxHeartbeats 2000000

private theorem smallWeight {B : Nat} (hB : 2 ≤ B) (w : List Nat)
    (hc : canonical B w) (ht : three B w) (hh : ¬ 2 < weight w) : good B w := by
  have hw : weight w = 1 ∨ weight w = 2 := by
    have hp : 0 < weight w := by
      obtain ⟨_,a,v,rfl,ha⟩ := hc
      rw [weight,if_neg (by omega : a≠0)]
      omega
    omega
  apply (BaseCount.classify _ hc (by omega)).mpr
  obtain ⟨hd,a,v,rfl,ha⟩ := hc
  obtain ⟨ha',hv⟩ := digitsCons hd
  rw [weight, if_neg (Nat.ne_of_gt ha)] at hw
  have nilZeros : ∀ s : List Nat, weight s=0 → s = zeros s.length := by
    intro s h
    induction s with
    | nil => rfl
    | cons x s ih =>
      by_cases hx : x=0
      · subst x
        exact congrArg (List.cons 0) (ih (by simpa [weight] using h))
      · simp [weight,hx] at h;omega
  rcases hw with h1|h2
  · exact Or.inl ⟨a,v.length,ha,ha',congrArg (List.cons a) (nilZeros v (by omega))⟩
  obtain ⟨i,b,u,rfl,hb⟩ := getSecond (w:=v) (by omega)
  obtain ⟨hb',_⟩ := digitsCons (digitsSplit hv).2
  rw [wtAppend,wtZero,weight,if_neg (Nat.ne_of_gt hb)] at h2
  have hu := nilZeros u (by omega)
  refine Or.inr ⟨a,b,i,u.length,ha,ha',hb,hb',?_,?_⟩
  · unfold BaseCount.two
    exact congrArg (fun v => a :: (zeros i ++ b::v)) hu
  · apply PrimePower.threeQualified _ _ _ _ _ (by omega) ha hb
    unfold BaseCount.two
    rw [← hu]
    exact ht

theorem atTwelve (w : List Nat) (hc : canonical 12 w) :
    good 12 w ↔ three 12 w := by
  refine ⟨fun h => edgesThree (by decide) (goodEdges h),?_⟩
  intro ht
  apply smallWeight (by decide) w hc ht
  intro hx
  obtain ⟨a,b,d,k,y,t,c,_⟩ := cutOfThree hc ht hx
  exact noTwelve c

/-- The alternative sieve proves the whole decimal observation a second time. -/
theorem decimalAgain (w : List Nat) (hc : canonical 10 w) (hg : good 10 w) :
    weight w = 1 ∨ weight w = 2 := by
  have hp : 0 < weight w := by
    obtain ⟨_,a,t,rfl,ha⟩ := hc
    rw [weight,if_neg (by omega : a≠0)]
    omega
  by_cases hx : 2 < weight w
  · obtain ⟨a,b,d,k,y,t,c,_⟩ := cutOfEdges hc (goodEdges hg) hx
    exact False.elim (noTen c)
  omega

private theorem primeCert {p : Nat} (hp : 2 ≤ p)
    (h : (allUpTo p fun i => decide (i ∣ p → i=1 ∨ i=p)) = true) : PrimePower.isPrime p := by
  refine ⟨hp,?_⟩
  intro i hd
  have hi : i ≠ 0 := by
    intro e
    subst i
    rw [Nat.zero_dvd] at hd
    omega
  exact (of_decide_eq_true (allUpTo_spec h (by omega : 0<i)
    (Nat.le_of_dvd (by omega) hd))) hd

private theorem belowFourteen {B : Nat} (lo : 2 ≤ B) (hi : B < 14)
    (e6 : B ≠ 6) (e10 : B ≠ 10) (e12 : B ≠ 12) : PrimePower.isPrimePower B := by
  have splitB : B=2 ∨ B=3 ∨ B=4 ∨ B=5 ∨ B=7 ∨ B=8 ∨ B=9 ∨ B=11 ∨ B=13 := by omega
  rcases splitB with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,1,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨3,1,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨2,2,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨5,1,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨7,1,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨2,3,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨3,2,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨11,1,primeCert (by decide) (by decide),by decide,rfl⟩
  · exact ⟨13,1,primeCert (by decide) (by decide),by decide,rfl⟩

theorem smallBases {B : Nat} (lo : 2 ≤ B) (hi : B < 14)
    (w : List Nat) (hc : canonical B w) : good B w ↔ three B w := by
  by_cases e6 : B=6
  · subst B; exact Six.goodIffThree w hc
  by_cases e10 : B=10
  · subst B; exact Parameters.goodIffThree w hc
  by_cases e12 : B=12
  · subst B; exact atTwelve w hc
  exact PrimePower.goodIffThree (belowFourteen lo hi e6 e10 e12) w hc

/-- 9237 followed by seven zeros, written with base-fourteen digits.
The interior block 23 has value 31 and does not divide the number. -/
def example14 : List Nat := [9,2,3,7,0,0,0,0,0,0,0]

theorem failsAtFourteen :
    canonical 14 example14 ∧ three 14 example14 ∧ ¬ good 14 example14 := by
  refine ⟨⟨?_,9,_,rfl,by decide⟩,?_,?_⟩
  · simp [example14,digits]
  · apply (threeAt (B:=14) (a:=9) (b:=2) (i:=0) (v:=[3,7,0,0,0,0,0,0,0])
      (by decide) (by decide)).mpr
    unfold tests
    decide
  · intro h
    have hx := h [9] [2,3] [7,0,0,0,0,0,0,0] rfl (by decide)
    exact absurd hx (by decide)

def fails (B : Nat) := ∃ w, canonical B w ∧ three B w ∧ ¬ good B w

theorem leastFailure : fails 14 ∧ ∀ B, 2 ≤ B → fails B → 14 ≤ B := by
  refine ⟨⟨example14,failsAtFourteen⟩,?_⟩
  rintro B lo ⟨w,hc,ht,hg⟩
  by_cases hi : B<14
  · exact False.elim (hg ((smallBases lo hi w hc).mpr ht))
  omega

end A383592.TestBoundary

#print axioms DigitFactors.cutWithValue
#print axioms A383592.Sieve.sound
#print axioms A383592.Sieve.noTen
#print axioms A383592.Sieve.noTwelve
#print axioms A383592.Six.uniqueCut
#print axioms A383592.Six.specialFacts
#print axioms A383592.Six.exceptionalIff
#print axioms A383592.Six.extraCount
#print axioms A383592.Six.totalSix
#print axioms A383592.Six.countSix
#print axioms A383592.Six.classification
#print axioms A383592.Six.threeTests
#print axioms A383592.TestBoundary.decimalAgain
#print axioms A383592.TestBoundary.atTwelve
#print axioms A383592.TestBoundary.smallBases
#print axioms A383592.TestBoundary.failsAtFourteen
#print axioms A383592.TestBoundary.leastFailure
