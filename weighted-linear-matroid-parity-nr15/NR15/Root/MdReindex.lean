import NR15.Root.MdReshuffle
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h t m j d D i l k : ℕ} {T : ι → ℝ} {M : Mem (Pile F)}
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR53.Wedge.Spin.Crop
variable {κ κ' : Replace.Packet F} {V' : Grid F} {r' ρ' : Fin m → Fin m} {e : Fin m ↪ Fin n}

/-- A view of a first-contact array after the active axes have been
renumbered. Entries for two legs of the same real or frozen pair are
never required. -/
def Image (e : Fin m ↪ Fin n) (s : Fin n → Bool) (r : Fin n → Fin n) (V V' : Grid F) :=
  ∀ i j, s (e i) = true → s (e j) = false → r (e i) ≠ r (e j) →
    V' i.val j.val = V (e i).val (e j).val

theorem image_read
    (w : Slots e (orderTag n κ) (orderTag m κ'))
    (u : Image e s r V V') (l : ∀ i, e (r' i) = r (e i))
    {L : Set (Fin n)} {M : Set (Fin m)}
    (d : k ≤ κ.1) (p : ∀ i, i ∈ M ↔ e i ∈ L) (a : recall r κ s V k L A) :
    recall r' κ' (s ∘ e) V' k M (A.pull (incl F e)) := by
  intro i x b j y f h q
  have h' : r (e i) ≠ r (e j) := by rw [← l,← l];exact e.injective.ne h
  rw [u _ _ b f h',at_entry]
  refine a _ ((p i).mp x) b _ ((p j).mp y) f h' (fun k t z => q _ t ?_)
  exact ⟨(w.zone _ (t.trans_le d) _).mpr z.1,(w.zone _ (t.trans_le d) _).mpr z.2⟩

theorem reindex
    (upper : Upper.Routed (orderTag n κ) (recall r κ s V) true 0 c ρ π τ (signs s) Q A₀)
    (top : recall r κ s V κ.1 Set.univ A)
    (length : κ.1 = c.nodes)
    (uniform : c.uniform (signs s))
    (direct : Legal τ (signs s) A)
    (openAt : Blank c.full A)
    (labels : Refill.Labels r ρ c)
    (leaves : c.FitsLeaves π (signs s))
    (lasting : c.Lasting ρ (signs s))
    (w : Slots e (orderTag n κ) (orderTag m κ'))
    (subset : c.zone ⊆ Set.range e) (u : Image e s r V V')
    (l : ∀ i, e (r' i) = r (e i))
    (p : ∀ i, e i ∈ c.hidden → e (ρ' i) = ρ (e i)) :
    ∃ c' Q' A₁, UpperFrame e c c' ∧ Tracks e A₀ A₁ ∧ Projects e Q Q' ∧
      Upper.Routed (orderTag m κ') (recall r' κ' (s ∘ e) V')
        true 0 c' ρ' (π ∘ e) (τ ∘ e) (signs (s ∘ e)) Q' A₁ ∧
      recall r' κ' (s ∘ e) V' κ'.1 Set.univ (A.pull (incl F e)) ∧
      Upper.Kept (orderTag m κ').Known true 0 c' ρ'
        (π ∘ e) (τ ∘ e) (signs (s ∘ e)) Q' A₁ ∧
      κ'.1 = c'.nodes ∧ c'.uniform (signs (s ∘ e)) ∧
      Legal (τ ∘ e) (signs (s ∘ e)) (A.pull (incl F e)) ∧ Blank c'.full (A.pull (incl F e)) ∧
      Refill.Labels r' ρ' c' ∧ c'.FitsLeaves (π ∘ e) (signs (s ∘ e)) ∧
      c'.Lasting ρ' (signs (s ∘ e)) ∧
      Spin.physical (forestForm (A.pull (incl F e)) A₁) =
        (Spin.physical (forestForm A A₀)).submatrix e e := by
  have y : KeepsRead e (orderTag n κ) (recall r κ s V) (recall r' κ' (s ∘ e) V') :=
    fun _ h _ _ _ g => image_read w u l h.le g
  obtain ⟨c',Q',A₁,g,f,a,b⟩ := upper_visible w y upper subset (sign_odd s) p
  have e₀ : κ'.1 = κ.1 := w.length
  exact ⟨_,_,_,g,b,a,f,e₀.symm ▸ image_read w u l le_rfl (fun _ => Iff.rfl) top,
    f.kept,e₀.trans (length.trans g.nodes.symm),g.uniform uniform,legal e direct,
    g.full.blank openAt,labels.restrict g l p,g.fits leaves subset,
    g.lasting lasting subset p,b.physical _⟩

end NR15.Root.Slice
