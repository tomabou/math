import WLMI.BodyHeight.Reach

/-!
# Unconditional trace estimates and the fixed-level criterion

Every rank is bounded by the number of recorded instructions. A fixed
rank gives a polynomial independently of all intermediate field sizes.
The signed bound is independent of both rank and input precision.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Setup

variable {p : Compiler} {r n b d D : ℕ} {A B : Tab ℚ r n} {w : Fin n → ℚ} {ξ : Tape p r n}

def rank (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n) : ℕ := by
  classical
  exact Nat.find (show ∃ d, Classified p A B w ξ d from ⟨_,finite_level p A B w ξ⟩)

theorem rank_ok : Classified p A B w ξ (rank p A B w ξ) := by
  classical
  exact Nat.find_spec (show ∃ d, Classified p A B w ξ d from ⟨_,finite_level p A B w ξ⟩)

theorem rank_le (h : Classified p A B w ξ d) : rank p A B w ξ ≤ d := by
  classical
  exact Nat.find_min' (show ∃ d, Classified p A B w ξ d from ⟨_,finite_level p A B w ξ⟩) h

theorem controller_guard
    (hb : width p r n ≤ 2^b) (hc : Classified p A B w ξ d) (e : Event)
    (he : e ∈ trace p A B w ξ) :
    Guard ((radius w b (trace p A B w ξ).length)^(d+1)) e.1 e.2 := by
  have hw : Within b (p.run (r,n)).1.2 := hb
  have ha : ∀ a ∈ trace p A B w ξ, opPeak a.1 ≤ 2^b :=
    hw.observed_peak (.prod (inputValue (input A B w)) ((p.run (r,n)).1.1.load ξ))
  exact controlled_guard (fun _ h => level_size hb ha h) (hc e he)

def budget (w : Fin n → ℚ) (b t d : ℕ) :=
  let k := (radius w b t)^(d+1)
  k + weightBits w + t*(k+2)

/-- A bound on every nonfield leaf with one denominator for all real leaves. -/
def Nonfield (j : Journal V) (h : ℕ) :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2^h ∧
    (∀ e ∈ j.events, Covered D h e.2 ∧ Covered D h (e.1.apply e.2)) ∧
      Covered D h j.erase.eval.1

theorem nonfield (hb : width p r n ≤ 2^b) (hc : Classified p A B w ξ d) :
    Nonfield (body p (input A B w) ξ) (budget w b (trace p A B w ξ).length d) := by
  let c := (p.run (r,n)).1.2
  let x : V := .prod (inputValue (input A B w)) ((p.run (r,n)).1.1.load ξ)
  let t := (trace p A B w ξ).length
  let k := (radius w b t)^(d+1)
  have hk : b ≤ k := (show b ≤ radius w b t by unfold radius; omega).trans
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hw : Within k c := Within.mono (b:=b) hb hk
  have hx : (policy k).Good (WeightBits.initial k w) x := start_good k A B w _ ξ
  have h := preserve (c:=c) hw.conditions.1 hx
  obtain ⟨s,he,hr,ho⟩ := h.collect (hw.checked (controller_guard hb hc))
  have hg : s.bound ≤ budget w b t d := Ext.growth he
  exact ⟨s.den,s.pos,s.small.trans (Nat.pow_le_pow_right (by decide) hg),
    fun e h => ⟨Covered.mono (hr e h).1 hg,Covered.mono (hr e h).2 hg⟩,
    Covered.mono ho hg⟩

/-- This is independent of any hypothesis on the values of products or
inverses. The exponent in the last assertion may depend on the rank. -/
theorem actual (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n)
    (b : ℕ) (hb : width p r n ≤ 2^b) :
    let t := (run p (input A B w) ξ).2
    let L := trace p A B w ξ
    SignedRun (body p (input A B w) ξ) t ∧
      rank p A B w ξ ≤ L.length ∧ L.length ≤ t ∧
      Nonfield (body p (input A B w) ξ) (budget w b L.length (rank p A B w ξ)) := by
  exact ⟨signed_body A B w ξ le_rfl,rank_le (finite_level p A B w ξ),
    (Nat.le_add_left ..).trans (record_count p (input A B w) ξ),nonfield hb rank_ok⟩

def BoundedLevels (p : Compiler) : Prop :=
  ∃ d, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n), Classified p A B w ξ d

def FieldOperands (p : Compiler) : Prop :=
  ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    ∀ a ∈ trace p A B w ξ, History.Local (M*(inputBits A B w)^e) a.1 a.2

theorem cost_real_le {z : ℝ} (h : RealHeight z b) : costReal z ≤ 2^b := by
  obtain ⟨q,rfl,hh⟩ := h
  rw [costReal_cast]
  exact magnitude_le.mpr hh

theorem local_le {a : Instruction} {x : V} {g h k : ℕ} (hg : Guard g a x)
    (hh : History.Local h a x) (eg : g ≤ k) (eh : h ≤ k) : History.charge a x ≤ 2^k := by
  have gs := Nat.pow_le_pow_right (n:=2) (by decide) eg
  have hs := Nat.pow_le_pow_right (n:=2) (by decide) eh
  cases a <;> simp only [History.charge,Guard,History.Local,min_le_iff] at hg hh ⊢ <;>
    try exact Nat.zero_le _
  case rtimes => exact hg.imp (fun h => (cost_real_le h).trans gs) (fun h => (cost_real_le h).trans gs)
  case rinv => exact (cost_real_le hg).trans gs
  case nmul => exact hg.imp (fun h => h.trans gs) (fun h => h.trans gs)
  case kmul =>
    exact hh.imp (fun h => (magnitude_le.mpr h).trans hs) (fun h => (magnitude_le.mpr h).trans hs)
  case kinv => exact (magnitude_le.mpr hh).trans hs

theorem small_body {N f : ℕ}
    (hcode : ∀ r n, SetupPeak p r n (N * (1+r+n)^f))
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hl : BoundedLevels p) (hf : FieldOperands p) : SmallBody p := by
  obtain ⟨d,hd⟩ := hl
  obtain ⟨M,e,he⟩ := hf
  let F := 1 + 3*D + N + 4
  let j := (f+4)*(d+1)
  refine ⟨F^(d+1)+M,j+e,?_⟩
  intro r n A B w ξ a ha
  let b := inputBits A B w
  let t := (trace p A B w ξ).length
  have hb : 1 ≤ b := by unfold b inputBits; omega
  have ht' : t ≤ D*b^4 := (Nat.le_add_left ..).trans ((record_count p (input A B w) ξ).trans
    ((ht r n A B w ξ).trans (worst_le A B w D)))
  have hs : 1+r+n ≤ b := by unfold b inputBits; omega
  have h₀ : 1 ≤ b^(f+4) := Nat.one_le_pow _ _ hb
  have h₁ : weightBits w ≤ b^(f+4) :=
    (show weightBits w ≤ b by unfold b inputBits; omega).trans
      (Nat.le_self_pow (by omega) _)
  have h₂ := ht'.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hb (Nat.le_add_left 4 f)))
  have h₃ : N*(1+r+n)^f ≤ N*b^(f+4) := Nat.mul_le_mul_left N
    ((Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right hb (Nat.le_add_right ..)))
  have h₄ : radius w (N*(1+r+n)^f) t ≤ F*b^(f+4) := by
    unfold radius F
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  refine local_le (controller_guard (p:=p) (hcode r n).2.2
    (hd r n A B w ξ) a ha) (he r n A B w ξ a ha) ?_ ?_
  · have h := Nat.pow_le_pow_left h₄ (d+1)
    rw [Nat.mul_pow,← Nat.pow_mul] at h
    exact h.trans (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right hb
      (Nat.le_add_right ..)))
  · exact Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right hb (Nat.le_add_left ..))

end WLMI.BodyHeight
