import AllBases

/-!
# A second, purely arithmetical specification of the problem

A block of width j, after skipping i digits on the right, has value
(n / B^i) % B^j. There is deliberately no limit on i or j.
The main equivalence for positive decimal integers, decimalArithmetic,
uses only natural numbers, powers, division, remainder and divisibility.
-/
namespace A383592.Arithmetic
open DigitFactors
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def blockTest (B n : Nat) : Prop :=
  ∀ i j : Nat, 0 < n / B^i % B^j → n / B^i % B^j ∣ n

private theorem splitRight (w : List Nat) (j : Nat) (hj : j ≤ w.length) :
    ∃ u v, w = u ++ v ∧ v.length = j := by
  refine ⟨w.take (w.length-j),w.drop (w.length-j),(List.take_append_drop _ _).symm,?_⟩
  rw [List.length_drop]
  omega

private theorem dropRight {B : Nat} (hB : 0 < B) (u v : List Nat) (hv : digits B v) :
    DigitFactors.read B (u++v) / B^v.length = DigitFactors.read B u := by
  rw [readAppend,Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.pow_pos hB),
      Nat.div_eq_of_lt (small hv),Nat.zero_add]

private theorem takeRight {B : Nat} (u v : List Nat) (hv : digits B v) :
    DigitFactors.read B (u++v) % B^v.length = DigitFactors.read B v := by
  rw [readAppend,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (small hv)]

/-- The two specifications agree on every valid string, even with leading zeros. -/
theorem blockIff {B : Nat} (hB : 0 < B) {w : List Nat} (hw : digits B w) :
    blockTest B (DigitFactors.read B w) ↔ good B w := by
  constructor
  · intro h l s r he hs
    subst w
    have hr := digitsSplit hw
    have hsr := digitsSplit hr.1
    have q := h r.length s.length
    rw [dropRight hB _ _ hr.2,takeRight _ _ hsr.2] at q
    exact q hs
  · intro h i j hp
    have hi : i ≤ w.length := by
      by_cases e : i ≤ w.length
      · exact e
      have lt := Nat.lt_of_lt_of_le (small hw) (Nat.pow_le_pow_right hB (show w.length ≤ i by omega))
      rw [Nat.div_eq_of_lt lt,Nat.zero_mod] at hp
      omega
    obtain ⟨l,r,rfl,hr⟩ := splitRight w i hi
    obtain ⟨hl,hd⟩ := digitsSplit hw
    subst i
    rw [dropRight hB _ _ hd] at hp ⊢
    by_cases hj : j ≤ l.length
    · obtain ⟨u,s,rfl,hs⟩ := splitRight l j hj
      subst j
      rw [takeRight u s (digitsSplit hl).2] at hp ⊢
      exact h u s r rfl hp
    · have lt := Nat.lt_of_lt_of_le (small hl) (Nat.pow_le_pow_right hB (show l.length ≤ j by omega))
      rw [Nat.mod_eq_of_lt lt] at hp ⊢
      exact h [] l r rfl hp

/-- The literal definition using positive integers with canonical expansions. -/
theorem literalBlock {B n : Nat} (hB : 0 < B) {w : List Nat} (hw : digits B w)
    (he : DigitFactors.read B w=n) :
    everyExpansionDivides B n w ↔ blockTest B n := by
  subst n
  exact (literalIff hw rfl).trans (blockIff hB hw).symm

open A383592.Parameters

theorem decimalArithmetic (n : Nat) (hn : 0<n) :
    (∀ i j : Nat, 0 < n / 10^i % 10^j → n / 10^i % 10^j ∣ n) ↔
      (∃ a t : Nat, 1 ≤ a ∧ a ≤ 9 ∧ n = a*10^t) ∨
      (∃ a b d t : Nat, 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ d ∧
        n = (a*10^d+b)*10^t ∧ b ∣ a*10^d ∧ a*10^(d-1) ∣ b*10^t) := by
  change blockTest 10 n ↔ _
  constructor
  · intro h
    obtain ⟨w,hc,he⟩ := expansion (by decide : 1<10) n hn
    rw [← he] at h
    have hg := (blockIff (by decide : 0<10) hc.1).mp h
    rcases (classify w hc).mp hg with ⟨a,t,ha,ha',rfl⟩|⟨a,b,i,t,ha,ha',hb,hb',rfl,hq⟩
    · refine Or.inl ⟨a,t,ha,by omega,?_⟩
      simpa [DigitFactors.read] using he.symm
    · refine Or.inr ⟨a,b,i+1,t,ha,by omega,hb,by omega,by omega,?_,hq⟩
      rw [twoValue] at he
      exact he.symm
  · rintro (⟨a,t,ha,ha',rfl⟩|⟨a,b,d,t,ha,ha',hb,hb',hd,rfl,hq⟩)
    · have hc := oneCanonical (t:=t) ha (by omega)
      have he := (blockIff (by decide : 0<10) hc.1).mpr (goodOne a t)
      simpa [DigitFactors.read] using he
    · cases d with
      | zero => omega
      | succ i =>
        have hc := twoCanonical (b:=b) (i:=i) (t:=t) ha (by omega) (by omega)
        have he := (blockIff (by decide : 0<10) hc.1).mpr ((goodTwo a b i t ha hb).mpr hq)
        rw [twoValue] at he
        exact he

/-- A canonical digit string has precisely k+1 digits iff its value is in
[B^k, B^(k+1)). -/
theorem sizeIff {B : Nat} (hB : 1<B) {w : List Nat} (hc : canonical B w) (k : Nat) :
    w.length = k+1 ↔ B^k ≤ DigitFactors.read B w ∧ DigitFactors.read B w < B^(k+1) := by
  have hu := small hc.1
  obtain ⟨_,a,t,rfl,ha⟩ := hc
  have hl : B^t.length ≤ DigitFactors.read B (a::t) := by
    rw [DigitFactors.read]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_add_right _ _)
  rw [List.length_cons] at hu ⊢
  constructor
  · intro e
    have he : t.length = k := by omega
    rw [← he]
    exact ⟨hl,hu⟩
  · rintro ⟨h1,h2⟩
    by_cases e : k < t.length
    · have hp := Nat.pow_le_pow_right (show 0<B by omega) (show k+1 ≤ t.length by omega)
      omega
    by_cases e' : t.length < k
    · have hp := Nat.pow_le_pow_right (show 0<B by omega) (show t.length+1 ≤ k by omega)
      exact False.elim ((Nat.not_lt_of_le (Nat.le_trans hp h1)) hu)
    omega

/-- No decimal string or digit-list definitions appear in the counted predicate. -/
theorem exactArithmetic {B : Nat} (hB : 2 ≤ B) (k : Nat) :
    Enumeration.hasSize (fun n : Nat => B^k ≤ n ∧ n < B^(k+1) ∧
      ∀ i j : Nat, 0 < n / B^i % B^j → n / B^i % B^j ∣ n) (AllBases.total B (k+1)) := by
  have hp : 0 < B := by omega
  obtain ⟨L,hd,he,hl⟩ := AllBases.totalCorrect hB (k+1)
  refine ⟨L,hd,?_,hl⟩
  intro n
  rw [he]
  constructor
  · rintro ⟨_,w,hc,hw,hn,hf⟩
    have h := (sizeIff hB hc k).mp hw
    rw [hn] at h
    exact ⟨h.1,h.2,(literalBlock hp hc.1 hn).mp hf⟩
  · rintro ⟨h1,h2,hf⟩
    have hn := Nat.lt_of_lt_of_le (Nat.pow_pos hp) h1
    obtain ⟨w,hc,he⟩ := expansion hB n hn
    exact ⟨hn,w,hc,(sizeIff hB hc k).mpr (by rw [he]; exact ⟨h1,h2⟩),he,
      (literalBlock hp hc.1 he).mpr hf⟩

theorem decimalCount (n : Nat) (hn : 5 ≤ n) :
    Enumeration.hasSize (fun x : Nat => 10^(n-1) ≤ x ∧ x < 10^n ∧
      ∀ i j : Nat, 0 < x / 10^i % 10^j → x / 10^i % 10^j ∣ x)
      (if n%2=0 then (31*n-28)/2 else (31*n-37)/2) := by
  have hc := exactArithmetic (by decide : 2 ≤ 10) (n-1)
  rwa [show n-1+1=n by omega,AllBases.specializes,Parameters.countFormula n hn] at hc


/-- None of the three designated tests can be omitted from this criterion. -/
theorem irredundant :
    (¬ 3 ∣ 32500000 ∧ 32 ∣ 32500000 ∧ 2500000 ∣ 32500000) ∧
    (1 ∣ 125 ∧ ¬ 12 ∣ 125 ∧ 25 ∣ 125) ∧
    (1 ∣ 13 ∧ 13 ∣ 13 ∧ ¬ 3 ∣ 13) := by decide

/-- Counting integers in two ordinary numerical intervals, without digit words. -/
theorem arithmeticStep {B m : Nat} (hB : 2 ≤ B) (hm : B ≤ 2^m)
    (k : Nat) (hk : m*m + m*(m*m) ≤ k+1) :
    ∃ C : Nat,
      Enumeration.hasSize (fun x : Nat => B^k ≤ x ∧ x < B^(k+1) ∧
        ∀ i j : Nat, 0 < x / B^i % B^j → x / B^i % B^j ∣ x) C ∧
      Enumeration.hasSize (fun x : Nat => B^(k+2) ≤ x ∧ x < B^(k+3) ∧
        ∀ i j : Nat, 0 < x / B^i % B^j → x / B^i % B^j ∣ x)
        (C + BaseCount.sumPos (B-1) (fun r => (BaseCount.classSize B m r)^2)) := by
  refine ⟨_,exactArithmetic hB k,?_⟩
  have hx := exactArithmetic hB (k+2)
  rw [← AllBases.totalSquares hB hm (k+1) hk]
  exact hx

end A383592.Arithmetic

#print axioms A383592.Arithmetic.blockIff
#print axioms A383592.Arithmetic.literalBlock
#print axioms A383592.Arithmetic.decimalArithmetic
#print axioms A383592.Arithmetic.sizeIff
#print axioms A383592.Arithmetic.exactArithmetic
#print axioms A383592.Arithmetic.decimalCount
#print axioms A383592.Arithmetic.irredundant
#print axioms A383592.Arithmetic.arithmeticStep
