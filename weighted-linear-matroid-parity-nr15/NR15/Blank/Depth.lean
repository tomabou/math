import NR15.Blank.Passage

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable [NeZero n] {ρ φ : Fin n → Fin n} {w : Set (Fin n) → Bool → Prop}
  {l h : ℤ} {α β : Spin.Structure (Fin n)}

variable {e f : Fin n ≃ Fin n} {g : Upper (Fin n)} {τ : Fin n → Fin n}
  {θ : Fin n → Bool} {κ : Replace.Packet F} {r r' r'' t t' t'': ℕ}

open NR15.Flag.Glass

def Low (N H x : ℕ) (c : Upper (Fin n)) (μ : Replace.Packet F) (χ : Fin n → Bool) (u : ℕ) :=
  ∀ i : Fin n, (if i ∈ c.hidden then allowance μ i.val else amount n μ χ (charged N H x χ ∅) i) ≤ u

theorem on_axis :
    ζ ∈ Old.area n μ k ↔ has μ ζ.val k = true := Iff.rfl

theorem time_all :
    amount n μ χ (fun _ _ => True) ζ = allowance μ ζ.val := by
  unfold amount allowance
  refine sum_congr rfl (fun k _ => ?_)
  simp only [and_true, on_axis]

theorem time_le : amount n μ χ w ζ ≤ allowance μ ζ.val := by
  unfold amount allowance
  refine sum_le_sum (fun k _ => ?_)
  by_cases q : has μ ζ.val k = true
  · rw [ite_eq_left q]; split <;> omega
  have : ζ ∉ Old.area n μ k := mt on_axis.mp q
  rw [ite_eq_right (mt And.left this)]; exact Nat.zero_le _

theorem low_of_small (v : ∀ i : Fin n, allowance μ i.val ≤ m) :
    Low N H b c μ χ m := by
  intro i
  split <;> first | exact v i | exact time_le.trans (v i)

theorem Passage.low (z : Passage N H a e c ρ μ χ d φ ν ψ r t)
    (u : Low N H b c μ χ m) (h : a+2 ≤ b) (s₀ : max r m+t ≤ s) :
    Low N H b d ν ψ s := by
  intro i
  have y := u (e i)
  rw [← z.hidden] at y
  split
  · next he =>
    rw [ite_eq_left he] at y
    exact (z.roof _ he).trans ((Nat.add_le_add_right (max_le_max le_rfl y) _).trans s₀)
  · next he =>
    have p := z.due b h i
    unfold dues at p
    rw [ledger_clear he,ledger_clear (mt (z.hidden i).mpr he)] at p
    rw [ite_eq_right he] at y
    exact p.trans ((Nat.add_le_add_right (y.trans (le_max_right _ _)) _).trans s₀)

theorem slot_count {w : Set (Fin n) → Bool → Prop} {p : ℕ → Prop}
    (z : ∀ k < μ.1, 0 < (μ.2.1.2 k).2.2.2.1)
    (e : ∀ k < μ.1, p k → w (Old.area n μ k) (χ (Old.pin n μ k))) :
    #((range μ.1).filter (fun k => p k ∧ ζ ∈ Old.area n μ k)) ≤ amount n μ χ w ζ := by
  calc
    _ = ∑ k ∈ range μ.1, if p k ∧ ζ ∈ Old.area n μ k then 1 else 0 := by
      rw [← sum_filter]; simp
    _ ≤ _ := by
      refine sum_le_sum (fun k hk => ?_)
      rw [mem_range] at hk
      split
      · next v =>
        rw [ite_eq_left (And.intro v.2 (e k hk v.1))]
        have u := z k hk
        omega
      · exact Nat.zero_le _

theorem entire_depth (z : ∀ k < μ.1, 0 < (μ.2.1.2 k).2.2.2.1) :
    #((range μ.1).filter (fun k => ζ ∈ Old.area n μ k)) ≤ allowance μ ζ.val := by
  rw [← time_all (χ:=fun _ => true)]
  simpa only [true_and] using slot_count (ζ:=ζ) (χ:=fun _ => true) (w:=fun _ _ => True) (p:=fun _ => True)
    z (fun _ _ _ => trivial)

theorem Low.shaded (v : Low N H b c μ χ t)
    (z : ∀ k < μ.1, 0 < (μ.2.1.2 k).2.2.2.1) (i : Fin n) (h : i ∈ c.hidden) :
    #((range μ.1).filter (fun k => i ∈ Old.area n μ k)) ≤ t := by
  exact (entire_depth z).trans (by simpa only [ite_eq_left h] using v i)

theorem Low.marked (v : Low N H b c μ χ t)
    (z : ∀ k < μ.1, 0 < (μ.2.1.2 k).2.2.2.1) {y : ℕ} (u : b ≤ y) :
    Depth n μ (Weave.marked N H y χ μ) t := by
  intro i
  have l := v i
  refine (slot_count (w:=charged N H b χ ∅) (χ:=χ) z ?_).trans ?_
  · exact fun _ _ e => charged_mono u (Set.Subset.refl _) (charged_marked.mpr (.inl e))
  · split at l
    · exact time_le.trans l
    · exact l


end NR15.Flag.Lobby
