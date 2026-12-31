import NR53.InitLabPeriodSelected
import NR53.RestitchKeep

/-! Each visible record is wholly inside a real component. Its preceding and enclosing virtual siblings require no directory access. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
namespace Bound

theorem record_upper
    (q : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) a o X ρ π p s P B)
    (label : Refill.Labels root ρ X)
    (even : X.FitsLeaves π s)
    (base : ∀ i ∈ X.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ X.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o X.zone) (fits : FitsInside X.full B E)
    (u : o ≤ k) (h : k < o + X.nodes)
    (m : ∀ i, Selected x n k i ↔ i ∈ L) (hidden : Disjoint L X.hidden) :
    Record x root E k L := by
  induction q with
  | real q => exact record_real q label even base paint clean fits u h m
  | cut => exact ((Nat.not_lt_of_ge u) h).elim
  | @merge o α β ρ π p s P₀ P₁ A₀ A₁ c d sep l r =>
    obtain ⟨y,z⟩ := fits.join c.kept.taped.built.confined d.kept.taped.built.confined sep
    rw [Upper.nodes,← Nat.add_assoc] at h
    rcases lt_or_ge k (o+α.nodes) with t|t
    · exact l label.1 even.1 (fun _ v => base _ (.inl v)) (fun _ v => paint _ (.inl v))
        (clean.sub Set.subset_union_left) y u t (hidden.mono_right Set.subset_union_left)
    exact r label.2 even.2 (fun _ v => base _ (.inr v)) (fun _ v => paint _ (.inr v))
      (clean.next sep c.kept.taped.span) z t h (hidden.mono_right Set.subset_union_right)

  | @raise o α ρ π p s P₀ A₀ l j v hj A c pos held allow legal off cross sm range all entry data ih =>
    rw [Upper.nodes,← Nat.add_assoc] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with t|t
    · subst k
      have zone : L = α.zone := Set.ext fun i => (m i).symm.trans (entry.area i)
      subst L
      obtain ⟨t,g,y,r⟩ := collapse c label even hidden
      exact ⟨_,_,_,_,_,_,_,_,_,.raise r pos held allow legal off cross sm range all
        (t.symm ▸ entry) (t.symm ▸ data),congrArg (o+·) t,rfl,g,y,base,paint,clean,fits⟩
    exact ih label even base paint clean (c.kept.taped.built.down fits cross) u t hidden
  | adjust _ _ y v =>
    exact v (label.congr (fun _ z => (y _ z).2.2.2.symm))
      (even.congr (fun _ z => ⟨(y _ z).1.symm,(y _ z).2.2.1.symm⟩))
      (fun _ z => (y _ z).1.trans (base _ z))
      (fun _ z => (y _ z).2.2.1.trans (paint _ z)) clean fits u h hidden

/-! Recover the local badge and price law at any real record, even after the later page writes. -/
def library (x : Refill.File F) (m : ℕ) (name : Mem ℕ) (b : Addr) :=
  rebuild (rekey x name) m (tips m b name)

def CertifiedAt (x : Refill.File F) (τ : Reprice.Task (Ordinary.Name m S) n)
    (name : Mem ℕ) (b : Addr) (k : ℕ) (j : Fin n) (L : Set (Fin n)) :=
  ∃ p A,
    Past (x.pile n (k+1)) (fun i => x.table.2 i.val) p j L ∧
    Badge (ticket τ) (IndexStack.memory (library x m name b) (small n x.rows) (tones n x.rows))
      (tones n x.rows) p (x.pile n (k+1)) j L A

set_option maxHeartbeats 700000 in
theorem Spread.certify (w : Spread x name τ b root) (v : Record x root E k L)
    (active : ∀ i ∈ L, ∃ k, ticket τ i k)
    (visible : ∀ i ∈ L, Recording.label τ (root i) = Recording.label τ i)
    (time : k < x.count) (pin : j ∈ L) (edge : x.pin n (k+1) j = j) :
    CertifiedAt x τ name b k j L := by
  obtain ⟨o,a,α,l,π,p,s,P,B,e,rfl,rfl,lab,even,base,paint,clean,fit⟩ := v
  obtain ⟨f,Q,d⟩ := w.real_station e lab visible active base paint clean
  obtain ⟨g,G,t⟩ := local_placed e w.current lab even base paint clean fit
  rw [Spin.Structure.nodes,← Nat.add_assoc] at d t

  have y : g j = j := (t.live pin).pin.symm.trans edge
  have u : f j = j := by
    have t := (d.live pin).pin
    simp only [File.pin,cell_eq (w.align (visible _ pin))] at t
    exact t.symm.trans edge
  have area : {i | (Spin.Structure.stretchBy l α).together i j} = α.zone :=
    Set.ext fun _ => and_iff_left pin
  have tag := (d.part _ (d.split.inside _ pin)).badge
  have hist := (t.part _ (t.split.inside _ pin)).past
  rw [← component_eq d.split pin,area,u] at tag
  rw [← component_eq t.split pin,area,y] at hist
  refine ⟨p,Q j,?_,?_⟩
  · intro i h
    dsimp only
    rw [← base i h]
    exact hist _ h
  have z := Restitch.keep w.setup.width (m:=x.count) time tag
  apply z.move IndexStack.flexible (Refill.odd _ _) (fun _ _ => rfl)
  intro i h
  rw [File.pile,File.pile,cell_eq (w.align (visible _ h))]
  exact Pile.Same.refl _

end Bound

end NR53.Branched.Rescan.Period
