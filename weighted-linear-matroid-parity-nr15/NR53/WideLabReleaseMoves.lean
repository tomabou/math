import NR53.WideLabSessionSteady
import NR53.LeadPlaced
import NR53.WideLabReleaseLevels
import NR53.InitLabPeriodExitSight
import NR53.WideLabAlignMotion
import NR53.WideLabLedgerFilled

/-! Retain the exact frame and the orientation witnesses when rebuilding the full unmuted package. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
open Ledger.Masks
variable {σ : Script} {u u₀ : Grid F} {grades : ℕ → ℤ}

set_option maxHeartbeats 1000000 in
theorem assemble {v₀ : Addr} (z : Placed τ a e x v c) (t : ∀ i, τ.toll (.inl i) = pairFee J w i)
    (u : Holds A w L J S a d v₀ l x.2.1) (b : Archived a α q x.2.1 true x.2.2)
    (y : Twin a (shades n x.2.1)) :
    ∃ γ P₂ A₂ M, AlignedFile A w L J S l τ (arrange x v c) γ (q ∘ e) P₂ A₂ M ∧
      γ.nodes = α.nodes ∧ ∃ η, Spin.Crop.Frame e α η ∧ Spin.SameLevels η γ := by
  obtain ⟨C,s,basis,r,_⟩ := u.form
  obtain ⟨P₀,A₀,H,g,h,j,k⟩ := b.stored
  have w₀ : leafBits n x.2.1 = s := funext r.color
  subst s
  rw [same_board r] at k
  have a' := z.assigned
  obtain ⟨β,Q,D,f,v',d₀,a₁⟩ := a'.rebuild r (z.maps.includes b.sites) g b.length j k
  have area := z.maps.zone f b.sites
  have legs := z.maps.ends b.sites g.taped.built f
  obtain ⟨γ,Q₂,g',t',e',_⟩ := v'.orient_levels legs (Refill.odd _ _)
  have s' : γ.nodes = α.nodes := g'.same.nodes.trans f.nodes
  have x₀ : topForm (H.pull (incl F e)) D = C.submatrix e e :=
    (d₀.physical H).trans (congrArg (fun X => Matrix.submatrix X e e) k)
  have r' := a'.board r
  rw [a'.rows_first] at r'
  refine ⟨γ,Q₂,D,H.pull (incl F e),⟨a'.bound,g'.same.zone.trans area,z.head,e',t',
    b.length.trans s'.symm,a₁,?_,?_,g'.same.blank (f.blank j),z.light,z.names,z.mark,
    u.mask,?_,z.uniform,?_,?_,same_rate a' z.maps u.cost,t⟩,s',β,f,g'⟩
  · intro i w
    have m : e i ∉ α.zone := f.mem.not.mp (area.symm ▸ w)
    change q (e i) = leafFees _ x.table i
    rw [a'.fees]
    exact b.other _ m
  · change Wedge.Legal (q ∘ e) (tones m x.rows) (H.pull (incl F e))
    rw [← ztones a']
    exact Spin.Crop.legal e h
  · rw [x₀]
    exact r'
  · change Twin (Branched.layout τ) (tones m x.rows)
    rw [← ztones a']
    exact z.maps.twin y
  · rw [x₀]
    exact z.maps.basis basis

/-! Read a played session through both the full and muted tables and derive priority in each. -/
section

structure Played (σ : Script) (u : Grid F) (x : Branched.Shrink F)
    (α : Spin.Structure (Fin n)) (q : Fin n → ℤ) : Prop where
  size : σ.width = n
  count : σ.count = α.nodes
  archived : x.2.2 = σ.refreshed n u
  fees : ∀ i : Fin n, x.2.1.2 i.val = σ.prices i.val
  session : ∃ P₀ A₀, Kept (WrittenAt (σ.session n u)) true 0 α
    (leafFees n x.2.1) q (shades n x.2.1) P₀ A₀

namespace Played
variable (b₀ : Played σ u x α q) (z₀ : Placed τ a e x v c) (a₀ : Branched.Aligned a α)
include b₀ z₀ a₀

theorem ink :
    Script.Inked σ u (arrange x v c).1 e α.zone ∧
    Script.Inked σ u (clean (arrange x v c)).1 e α.zone := by
  obtain ⟨P₀,A₀,w⟩ := b₀.session
  have a := z₀.maps.includes a₀
  refine ⟨Script.inked ?_ a w b₀.count,Script.inked ?_ a w b₀.count⟩ <;>
    rw [Script.tape,← b₀.archived] <;> exact z₀.assigned.slots

theorem priority :
    Restitch.Priority (arrange x v c).1 m ∧
    Restitch.Priority (clean (arrange x v c)).1 m := by
  obtain ⟨u₁,u₂⟩ := b₀.ink z₀ a₀
  refine ⟨u₁.priority b₀.size ?_,u₂.priority b₀.size ?_⟩
  · intro i _
    change leafFees m x.table i = _
    rw [z₀.assigned.fees]
    exact b₀.fees _
  intro i h
  have y : i ∈ realm τ := by
    rw [← z₀.maps.real]
    rw [a₀.zone] at h
    exact h
  have p₀ := fees_read (x:=(arrange x v c).1) z₀.mark z₀.assigned.size
  change leafFees m (cleanFile (arrange x v c).1 c).table i = _
  rw [p₀,maskFee,ite_eq_right (real_active τ y)]
  change leafFees m x.table i = _
  rw [z₀.assigned.fees]
  exact b₀.fees _

theorem trace (b : Rebuilt A w L J S l (clean (arrange x v c))) :
    Restitch.Traced (σ.session n u) (shades n x.2.1) [] (clean (arrange x v c)).1 e α.zone := by
  have p := (b₀.priority z₀ a₀).2
  apply (b₀.ink z₀ a₀).2.traced
  · intro i _
    exact (congrFun (ztones (x:=x) z₀.assigned) i).symm
  have r : (clean (arrange x v c)).1.width = m := z₀.assigned.size
  have t := b.rules (r.symm ▸ p)
  rw [r] at t
  exact t

end Played

end

/-! Archive an exact saved session, then derive a complete labeled depot and the pivot rule used for batching. -/
section
open Branched.Rescan.Period.Bound
variable {cap age : ℕ} {η : Spin.Structure (Fin m)} {j₀ : Fin m}
  {lit₀ : Fin m → Bool}

structure Installed (σ : Script) (u : Grid F) (x : Branched.Shrink F)
    (α : Spin.Structure (Fin n)) (q : Fin n → ℤ) (a : Layout p S n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (l : Ordinary.Answer) : Prop where
  played : Played σ u x α q
  file : Archived a α q x.2.1 true x.2.2
  twin : Twin a (shades n x.2.1)
  holds : ∃ v₀ d₀, Holds A w L J S a d₀ v₀ l x.2.1

theorem install (v₀ : Addr) (b : Branched.Aligned a α)
    (j : Branched.Names a v₀) (k : Branched.Masks l J S)
    (price : Rates a J w L π) (u₁ : α.uniform s) (y₀ : Twin a s)
    (a₀ : ∀ i ∉ α.zone, q i = π i)
    (base : BaseForm A J S a C) (f : Flip.Encodes x.2.1.1 C side₀)
    (paint : signs side₀ = s) (leaf : leafFees n x.2.1 = π)
    (count : σ.count = α.nodes) (width : σ.width = n)
    (pack : x.2.2 = σ.refreshed n u) (pr : ∀ i : Fin n, σ.prices i.val = π i)
    (sv : Saved (σ.session n u) α π q s C) :
    Installed σ u x α q a A w L J l := by
  have e : leafBits n x.2.1 = side₀ := funext f.color
  subst π s side₀
  obtain ⟨P₀,B,H,display,eq,z,_⟩ := sv
  refine ⟨⟨width,count,pack,fun i => (pr i).symm,P₀,B,z⟩,
    ⟨b,u₁,a₀,?_,P₀,B,H,?_,display.legal,display.cross,?_⟩,y₀,v₀,_,
      j,k,⟨_,_,base,f,rfl⟩,price⟩
  · rw [pack]
    exact count
  · rw [pack]
    exact Script.again z
  rw [eq,same_board f]

theorem Installed.assembled (z : Installed σ u x α q a A w L J l)
    (r : Placed τ a e x v c) (t : ∀ i, τ.toll (.inl i) = pairFee J w i) :
    Restitch.Priority (arrange x v c).1 m ∧
    Restitch.Traced (σ.session n u) (shades n x.2.1) [] (clean (arrange x v c)).1 e α.zone ∧
    ∃ γ P₂ A₂ M, AlignedFile A w L J S l τ (arrange x v c) γ (q ∘ e) P₂ A₂ M ∧
      γ.nodes = α.nodes ∧ ∃ η, Spin.Crop.Frame e α η ∧ Spin.SameLevels η γ := by
  obtain ⟨v₀,d₀,f⟩ := z.holds
  obtain ⟨γ,P₂,A₂,M,g,b⟩ := assemble r t f z.file z.twin
  exact ⟨(z.played.priority r z.file.sites).1,
    z.played.trace r z.file.sites ⟨m,τ,γ,_,P₂,A₂,_,g.clean⟩,γ,P₂,A₂,M,g,b⟩

/-! Projection cannot add rows and orienting leaf pairs does not affect the exposure depth. -/
theorem levels (v : Spin.SameLevels α β)
    (u : Sight side₀ cap i α age) : Sight side₀ cap i β age := by
  induction v generalizing age with
  | refl => exact u
  | pair j k =>
    cases u with
    | here m t =>
      have y := (Spin.Equivalent.pair j k).zone
      exact .here (by rw [y];exact m) (by rw [y];exact t)
  | merge a b x y =>
    cases u with
    | here m t =>
      have e := (a.same.merge b.same).zone
      exact .here (by rw [e];exact m) (by rw [e];exact t)
    | left h => exact .left (x h)
    | right h => exact .right (y h)
  | raise v l c =>
    cases u with
    | here m t =>
      have e := (v.same.raise l).zone
      exact .here (by rw [e];exact m) (by rw [e];exact t)
    | under a h => exact .under a (c h)

theorem project_here (v : Spin.Crop.Frame e α γ) (a : e j₀ ∈ α.zone)
    (q : (Bands.rows side₀ α.zone).card ≤ cap) :
    Sight (side₀ ∘ e) cap j₀ γ age := by
  apply Sight.here (v.mem.mpr a)
  have b : (Bands.rows (side₀ ∘ e) γ.zone).map e ⊆ Bands.rows side₀ α.zone := by
    intro i h
    obtain ⟨k,g,rfl⟩ := mem_map.mp h
    obtain ⟨x,y⟩ := Bands.in_rows.mp g
    exact Bands.in_rows.mpr ⟨v.mem.mp x,y⟩
  have v₀ := Finset.card_le_card b
  rw [Finset.card_map] at v₀
  exact v₀.trans q

theorem projected (v : Spin.Crop.Frame e α γ)
    (u : Sight side₀ cap (e j₀) α age) :
    Sight (side₀ ∘ e) cap j₀ γ age := by
  induction v generalizing age with
  | void => exact u.mem.elim
  | pair j i =>
    cases u with
    | here h t => exact project_here (.pair _ _) h t
  | merge a b x y =>
    cases u with
    | here h t => exact project_here (.merge a b) h t
    | left h => exact .left (x h)
    | right h => exact .right (y h)
  | raise l a x =>
    cases u with
    | here h t => exact project_here (.raise l a) h t
    | under a h => exact .under a (x h)

/-! Relocating deferred cuts preserves the bounded-length witness for every visible axis. -/
theorem split (u : Sight side₀ cap i (.merge α β) age) :
    Sight side₀ cap i α age ∨ Sight side₀ cap i β age := by
  cases u with
  | left h => exact Or.inl h
  | right h => exact Or.inr h
  | here h t =>
    have w (L : Set (Fin n)) (p : L ⊆ α.zone ∪ β.zone) :
        (Bands.rows side₀ L).card ≤ cap := by
      apply le_trans _ t
      apply card_le_card
      intro i a
      exact Bands.in_rows.mpr ⟨p (Bands.in_rows.mp a).1,(Bands.in_rows.mp a).2⟩
    rcases h with h|h
    · exact .inl (.here h (w _ Set.subset_union_left))
    exact .inr (.here h (w _ Set.subset_union_right))

theorem moved {a b : Upper (Fin n)} (w : Upper.Align.Motion a b)
    (u : Sight side₀ cap i a.full age) : Sight side₀ cap i b.full age := by
  induction w generalizing age with
  | stay => exact u
  | next _ _ h g => exact g (h u)
  | join _ _ h g =>
    rcases split u with v|v
    · exact .left (h v)
    exact .right (g v)
  | @lift a b l w y =>
    change Sight side₀ cap i (.stretchBy l a.full) _ at u
    cases u with
    | here m h =>
      exact .here (by change i ∈ b.zone;rw [← w.props.1];exact m)
        (by change (Bands.rows side₀ b.zone).card ≤ _;rw [← w.props.1];exact h)
    | under h v => exact .under h (y v)
  | unit => exact .right u
  | rotate =>
    rcases split u with v|v
    · exact .left (.left v)
    rcases split v with h|h
    · exact .left (.right h)
    exact .right h
  | trade =>
    rcases split u with v|v
    · rcases split v with h|h
      · exact .left (.left h)
      exact .right h
    exact .left (.right v)

theorem fill {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {Γ : V₀ → Spin.Structure (Fin n)}
    {Q : Finset V₀} {a : Upper (Fin n)} (w : Filled Γ a α Q)
    (v : i ∉ a.hidden) (u : Sight side₀ cap i a.full age) : Sight side₀ cap i α age := by
  induction w generalizing age with
  | real => exact u
  | cut => exact (v u.mem).elim
  | merge _ _ _ x y =>
    rcases split u with h|h
    · exact .left (x (fun e => v (.inl e)) h)
    exact .right (y (fun e => v (.inr e)) h)
  | @rise l c α S w h =>
    change Sight side₀ cap i (.stretchBy l c.full) _ at u
    cases u with
    | here m b =>
      exact .here (by change i ∈ α.zone;rw [← w.zone];exact m)
        (by change (Bands.rows side₀ α.zone).card ≤ _;rw [← w.zone];exact b)
    | under b y => exact .under b (h v y)

/-! The postorder file, compressed pivot rule and exposure witnesses are produced for the same execution. -/
def Visible (a : Layout p S n) (V : Selection p) (side₀ : Fin n → Bool)
    (cap age : ℕ) (α : Spin.Structure (Fin n)) :=
  ∀ i ∈ V, Sight side₀ cap (a.leg (i,false)) α age

theorem Installed.restore (z : Installed σ u x α q a A w L J l)
    (r : Placed τ a e x v c) (t : ∀ i, τ.toll (.inl i) = pairFee J w i)
    (d : Visible a V (leafBits n x.2.1) cap age α)
    (good : Correct σ.1)
    (b : Deferred.Marks (σ.session n u) grades 0 σ.count α.zone (shades n x.2.1))
    (p : Script.Regular σ (shades n x.2.1) grades) :
    σ.Chains n u ∧ Restitch.Priority (arrange x v c).1 m ∧
    ∃ γ P₂ A₂ M, AlignedFile A w L J S l τ (arrange x v c) γ (q ∘ e) P₂ A₂ M ∧
      γ.nodes = α.nodes ∧ Visible (Branched.layout τ) V (rowBits m x.rows) cap age γ := by
  obtain ⟨pr,h,γ,P₂,A₂,M,g,ct,β,f,w₀⟩ := z.assembled r t
  refine ⟨Script.steady good z.played.size h p b,pr,γ,P₂,A₂,M,g,ct,?_⟩
  intro i e₀
  have y : e ((Branched.layout τ).leg (i,false)) = a.leg (i,false) := r.maps.pair _
  have edge := d i e₀
  rw [← y] at edge
  have u := levels w₀ (projected f edge)
  rw [r.assigned.rows_first] at u
  exact u

end

end NR53.Wedge.Spin.Deferred.Ledger.Restore
