import NR53.InitLabPeriodAfterUpdate
import NR53.WideLabSurveySize
import NR53.InitLabPeriodWindowBounds
import NR53.InitLabPeriodRegisterPrice
import NR53.WideLabSurveyStock
import NR53.InitLabPeriodCarriedThrough
import NR53.InitLabPeriodUnpacked
import NR53.InitLabPeriodArmed

/-! The selected principal block has equal numbers of the two sides. Restricting to survivors can only decrease the physical row count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open UpperFile UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
open Phys Refill Recovery.Extract Restart
open scoped Classical
variable {m d : ℕ} {S V : Selection d} {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : V ⊆ S} {z : Restart.Labels}
  {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D : ℕ} {len : Mem ℕ}
variable {e : Fin (z.width x.bitAt) ↪ Fin x.width}
    {τ' : Reprice.Task (Ordinary.Name m V) (z.width x.bitAt)}
    {φ f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
    {a : Upper (Fin (z.width x.bitAt))}
    {Q : FamilyOut F (Fin (z.width x.bitAt))}
    {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
    {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open Substitute.Pool Ordinary
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {sub₁ : chosen d a₁.2 ⊆ S}
   {τ₂ : Reprice.Task (Ordinary.Name m (chosen d a₁.2)) (z.width x.bitAt)}
namespace Bound

theorem row_restrict
    (h : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (u : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C e φ a Q G f T) :
    (x.packAt (x.updateAt z)).rows ≤ Fintype.card {i // s i = true} := by
  let n₁ := (x.packAt (x.updateAt z)).rows
  let j : Fin n₁ → Fin (z.width x.bitAt) := fun i => ⟨i.val,i.isLt.trans_le u.layout.bound⟩
  let b₁ : Fin n₁ → {i // switched s (Z++W) i = true} := fun i =>
    ⟨e (j i),(u.layout.row (j i)).mp i.isLt⟩
  have inj : Function.Injective b₁ := by
    intro i k eq
    have t : j i = j k := e.injective (congrArg Subtype.val eq)
    have d := congrArg Fin.val t
    exact Fin.ext d
  have l := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Flip.conserved h.values.alt h.values.graded g.reversal.regular] at l
  exact l

theorem supported_rank
    (h : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (ch : Chose Δ c.zone A₀ t) :
    x.height ≤ 2 * Fintype.card {i // s i = true} := by
  have flip : Flip.Correct x.flipArg (Spin.physical (forestForm A A₀)) s (Z++W) :=
    ⟨h.values,h.marked (g.reversal.mask ch),g.reversal.nodup,g.reversal.regular⟩
  exact (Flip.planned flip).width

/-! Reversal preserves the row budget, and the cached lookup and record counts of the regenerated file are polynomial in the analytical dimensions. -/
section
variable {N rank width span tick : ℕ}

theorem after_count
    (h : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (u : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C e φ a Q G f T)
    (supply : Wave.Stock x s M D rank N) :
    (x.packAt (x.updateAt z)).count ≤ 120*N := by
  have e := u.print.count.trans (u.print.frame.nodes.trans h.length.symm)
  exact e.le.trans (supply.linear.trans (Nat.mul_le_mul_right _ (by decide)))

set_option maxHeartbeats 1200000 in
theorem after_size {N₀ : ℕ}
    (h : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (u : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C e φ a Q G f T)
    (k : Reissued x z len τ₂ φ a) (el : Eligible x M D Z)
    (ch : Chose Δ c.zone A₀ t) (supply : Wave.Stock x s M D rank N)
    (window : WindowBounds x.width m rank width span tick N opt)
    (scale : span = opt.1^2) (pos : 1 ≤ opt.1)
    (high : opt.1 ≤ N₀) (room : 120*N ≤ N₀) (base : 32 ≤ N₀) :
    (afterUpdate x z len m width span tick).Size opt.1 N N₀ := by
  have lim : rank ≤ opt.1^12 := window.cap
  have max₀ := (supported_rank h g ch).trans (Nat.mul_le_mul_left _ supply.rank)
  have slots := el.records (show 2*x.height ≤ 4*rank by omega)
  have q : 1 ≤ opt.1^12 := Nat.one_le_pow _ _ pos
  have count₀ := after_count h u supply
  have rows₀ := (row_restrict h g u).trans (supply.rank.trans lim)
  have l₁ : tick < opt.1^2+2 := scale ▸ window.age
  refine ⟨pos,high,room,base,k.2.2.width.trans supply.width,?_,count₀,rows₀,scale,l₁⟩
  change x.notes.1 ≤ _
  omega

end

/-! Transfer the clock, the small-cut size invariant and the sparse file format without a second execution. -/
set_option maxHeartbeats 1400000 in
theorem after_clock {H₀ D₀ t₀ N : ℕ} {lit : Mem Bool}
    (h : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (u : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C e φ a Q G f T)
    (k : Reissued x z len τ' φ a) (el : Eligible x M D Z)
    (v : Carried lit s H₀ D₀ t₀ len x.job.1)
    (flags : ∀ i : Fin x.width, x.cut i.val = true → lit i.val = true)
    (count : (x.packAt (x.updateAt z)).count ≤ 120*N) (width : ℕ) :
    let y := afterUpdate x z len m width D₀ t₀
    Stationed y.stock (z.output x.bitAt) (ticket τ') D₀ width H₀ t₀ N
      (y.pins (z.width x.bitAt)) y.startData y.restored ∧
    Resilient (z.width x.bitAt) y.stock H₀ y.restored ∧
    y.Unpacked := by
  obtain ⟨w₀,k₀,_⟩ := k
  obtain ⟨q₀,f₀,T₀,t₁⟩ := u.face el
  obtain ⟨d₁,d₂⟩ := project_back u h el v flags
  let u₀ := z.signal F x.bitAt
  exact ⟨w₀.returned q₀ t₁ u₀ width (fun _ p => (k₀ _ p).1) (fun _ p => (k₀ _ p).2)
      d₁ d₂.spare count,
    w₀.covered q₀ t₁ u₀ width d₁ d₂,w₀.unpacked q₀ t₁ u₀ width d₁⟩

/-! The upper root and the next search both use the reentry record computed from the same reversal output. The budget follows every restriction of the ground set. -/
set_option maxHeartbeats 2400000 in
theorem after_rearm {rank H₀ width span tick N : ℕ} {lit : Mem Bool}
    (h : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (o : GateFacts τ π p s A) (nm : Named τ c root)
    (hw : W = singles (removed (Units τ) (chosen d a₁.2)))
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (v : Reindexed τ sub₁ z x.bitAt e τ₂)
    (loc : Locates z ((layout τ).restrict sub₁) (injectName τ sub₁))
    (u : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C e φ a Q G f T)
    (k : Reissued x z len τ₂ φ a) (el : Eligible x M D Z)
    (hi : (chosen d a₁.2).Nonempty)
    (cap : 5*Fintype.card {i // s i = true} ≤ opt.1^12) (supply : Wave.Stock x s M D rank N)
    (window : WindowBounds x.width m rank width span tick N opt)
    (carried : Carried lit s H₀ span tick len x.job.1)
    (flags : ∀ i : Fin x.width, x.cut i.val = true → lit i.val = true) :
    let y := afterUpdate x z len m width span tick
    ∃ (U V₀ : Type) (_ : Fintype U) (_ : Fintype V₀)
      (D₀ : Family F (Fin (z.width x.bitAt)) U) (R : Hubs D₀ V₀)
      (pieces : V₀ → FamilyOut F (Fin (z.width x.bitAt))),
      y.Armed (a₁:=a₁) τ₂ (completed φ τ₂) (C.pull (Crop.incl F e)) Q opt rank H₀ N R pieces := by
  have count₀ := after_count h u supply
  have rows₀ := (row_restrict h g u).trans supply.rank
  obtain ⟨st,r₁,p₁⟩ := after_clock h u k el carried flags count₀ width
  obtain ⟨w₀,k₀,r₀⟩ := k
  obtain ⟨a₂,a₃⟩ := surface_repacked u el (o.reversed nm hw h g v)
  obtain ⟨q₀,f₀,T₀,t₀⟩ := u.face el
  obtain ⟨U,V₀,u',v',D₀,R,pieces,result⟩ :=
    w₀.restage (a₁:=a₁) q₀ t₀ a₂ (v.signal loc) a₃ u.encoded u.uniform u.lasting
      (fun i l => (k₀ i l).1) (fun i l => (k₀ i l).2) hi
      ((Nat.mul_le_mul_left 5 (row_restrict h g u)).trans cap) width span tick
  exact ⟨U,V₀,u',v',D₀,R,pieces,window.restrict r₀.width,rows₀,st,r₁,p₁,result⟩

end Bound

end NR53.Branched.Rescan.Period
