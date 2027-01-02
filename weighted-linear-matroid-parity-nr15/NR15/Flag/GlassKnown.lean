import NR15.Flag.GlassInput

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}


theorem known [NeZero n]
    (h : Mid.Shelf.Ok z₀ c r ρ π τ w Q A₀ A)
    (s₀ : Mid.Shelf.Seen z₀ V c r ρ π τ w Q A₀ A)
    (g : Slice.Raw n w z₀.old D p₀)
    (few : d ≤ n) (color : w = rowBits n d)
    (v : Access c b m₀ a e π τ w A) :
    Known (ingress z₀ V d D p₀ b m₀) a e c r π τ w Q A₀ A := by
  let X := ingress z₀ V d D p₀ b m₀
  have read : Reading n X.pack.row r w :=
    ⟨h.width,few,color,h.names,by
      change Ordered z₀.width z₀.old
      rw [h.width]
      exact Charts.laminar g⟩
  have u : Upper.Routed (tag X.file n) (StoredAt n d X.file.blocks) true 0 c ρ π τ
      (signs w) Q A₀ :=
    read.upper s₀.upper h.labels (by intro _ l;omega)
  obtain ⟨routed,labels⟩ := normalized u h.labels
  have price : origins X.file n = π := funext h.fees
  have side : tones n d = signs w := by rw [color]; rfl
  have top : StoredAt n d X.file.blocks z₀.old.1 Set.univ A := by
    apply read.stored le_rfl s₀.top
    · intro i _ j _ q
      by_cases y : i ∈ c.zone
      · exact h.openAt i j (sameZone h.labels y q)
      by_cases l : j ∈ c.zone
      · exact (y (Spin.Structure.member (sameZone h.labels l q.symm)).2).elim
      have e : i = j := (h.scope _ y).symm.trans (q.trans (h.scope _ l))
      rw [e]
      exact A.alt _
    intro i _ j _ q
    obtain ⟨t,o,l⟩ := q
    exact h.openAt _ _ (h.tape.taped.kins (Nat.zero_le _) (by
      change t < z₀.old.1 at o
      rw [zero_add,← h.length]
      exact o) l.1 l.2)
  have y : Face X.file r c (topForm A A₀) τ Q A₀ := by
    change Face _ _ _ _ _ _ _
    refine ⟨?_,?_,h.tape.taped.built.surface h.openAt⟩
    · change Upper.Routed (tag X.file n) (StoredAt n d X.file.blocks) true 0 c r
        (origins X.file n) τ (tones n d) Q A₀
      rw [price,side]
      exact routed
    change c.FitsLeaves (origins X.file n) (tones n d)
    rw [price,side]
    exact h.leaves
  refine ⟨h.width,few,color,X.pack.check h.width g,h.names,h.fees,v.initial,
    slept v.space h.labels h.scope h.fixed,y,h.length,labels,
    ⟨top,?_,?_,h.openAt,v.silent,v.zero,v.even⟩,v.marks,⟨false,?_⟩⟩
  · intro i u
    exact (v.outside i (v.space.cover.symm ▸ u)).trans (h.fees i).symm
  · change Wedge.Legal τ (tones n d) A
    rw [side]
    exact h.direct
  intro i
  change rowBits n d _ = _
  rw [← color]
  exact v.clear _

theorem Known.expanded (v : Known X a e c r π τ w Q A₀ A) :
    ∃ f G, Unlit.Expanded e (fill X a).file c (completed r e) τ Q A₀ A f G := by
  have eq : (fill X a).file = refreshed n X.file a := by
    change (X.file.1,tab 0 X.pack.width (fun i => X.file.root (a i))) = _
    rw [v.width]
    rfl
  rw [eq]
  have y : Unlit.Landing e (refreshed n X.file a) c (completed r e) τ Q A₀ A := by
    have s := v.surface
    refine ⟨⟨s.stored,s.outside,s.legal,s.blank,s.silent,s.quiet,s.evenUnit⟩,v.width,
      v.small,v.sleep.realm,refresh_root v.keys v.links,?_,?_,v.sleep.face v.face a,v.count⟩
    · exact fun i h => v.sleep.outside (v.sleep.realm.symm ▸ h)
    intro i h
    have g := v.sleep.realm.symm ▸ h
    rw [v.sleep.same g,← v.sleep.realm]
    exact v.sleep.inside g
  obtain ⟨f,G,h⟩ := upper_complete v.face.tape v.links v.labels v.face.leaves
    (fun _ _ => rfl) (fun _ _ => rfl) v.count v.surface.blank
  exact y.full (v.sleep.tops v.face v.count v.links v.keys h)

end NR15.Flag.Glass
