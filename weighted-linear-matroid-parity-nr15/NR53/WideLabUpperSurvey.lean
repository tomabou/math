import NR53.WideLabUpperLift
import NR53.CableEntry
import NR53.CableRise
import NR53.WideLabUpperAnnotate
import NR53.CableIndex
import NR53.CableLine
import NR53.WideLabUpperEvidence
import NR53.WideLabUpperTapePost

/-! Kernel line and support data at an exposed ancestor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

theorem Flip.columnFact {α : Upper I} (c : Flip α ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (g : Spin A₀)
    (pre : Spin C₀) (co : Confined C₀ J) (dis : Disjoint J α.zone)
    (sh : σ.Shows o (C₀.trans A₁))
    (charge : ∀ i ∈ α.zone, σ.charge o i = q i)
    (req : ReadyAt σ Δ o α.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (sel : Exactly Δ α.zone Z)
    (u : LocalStep A v h B E.toLinearMap X Y p s q (twist Z s) k)
    (j₀ : vac (reform A v h B X Y 1) ≠ 0) (pos : 0 < l)
    (remote : Remote (reform A v h B X Y) α.zone) (hk : k ∈ α.zone) :
    ∃ a, ColumnFact σ Δ o α.zone s j Z a ∧
    KernelLine (oddMatrix (form (A₀.trans (liftAt A j v h))) Z (tipForm (A₀.trans (liftAt A j v h)) j)) (oddVector (form (A₀.trans (liftAt A j v h))) Z (tipForm (A₀.trans (liftAt A j v h)) j)) := by
  obtain ⟨a,r,rec₀,_⟩ := c.observed g pre co dis sh charge req sel u j₀ pos remote hk
  obtain ⟨L,V₀,hOp⟩ := sh
  have dl := c.link.direct g c.build.operator u.boundary j₀
  obtain ⟨goal,z,m₀,z₀,w⟩ := req.wanted Z c.link.nodup sel dl.1
  obtain ⟨l₀,l₁,y⟩ := dl.raw m₀ z₀
  have raw : ∃ r : F, r ≠ 0 ∧ ∀ i, σ.input o i =
      r * mat (reform A v h B X Y) (L (axis F i)) k := by
    refine ⟨l₀,l₁,fun i => ?_⟩
    have h₁ : L (axis F i) = mat A₁ (mat C₀ (axis F i)) := by
      change L.toLinearMap _ = _
      rw [V₀,unit_mat pre co.one];rfl
    rw [w i,y i,h₁,ahead co dis c.link.fresh c.build.operator remote hk]
    rfl
  have eq := goal.trans (c.endpoint u).1.symm
  obtain ⟨c₀,nz,num⟩ := Replace.changed_input hOp (M:=middle u.spin j₀) raw
  have good (i) (y : σ.uncut o i ≠ 0) : middle u.spin j₀ (axis F i) k ≠ 0 :=
    right_ne_zero_of_mul ((num i).symm.trans_ne y)
  have ins (i) (n : middle u.spin j₀ (axis F i) k ≠ 0) : i ∈ α.zone := by
    by_contra d
    exact n (remote.column d hk)
  refine ⟨a,⟨c.link.nodup,sel,rec₀.chose,(num a).trans_ne (mul_ne_zero nz r.coeff),
    (charge _ (ins _ r.coeff)).trans (r.price.trans eq.symm),r.side.symm.trans (c.endpoint u).2,
    fun i h => ins i (good i h),?_,?_⟩,dl.1⟩
  · intro i y
    exact eq.trans_le ((r.flag i k (good i y)).1.trans_eq (charge i (ins i (good i y))).symm)
  · intro i y
    exact r.side.symm.trans (r.flag i k (good i y)).2

/-! Recover a point on the raw normalized column before truncation. -/
theorem Stamped.inspect {idx : ℕ} {α : Upper I}
    (m₀ : Stamped σ idx C₀ α ρ π p s P₀ A₀ w b x)
    (pre : Prior σ idx α.zone C₀) (ch : Chose Δ α.zone A₀ x)
    (req : ReadyAt σ Δ (idx+α.nodes) α.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (sp : Spin A₀)
    (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ α.zone) (g : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (f : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j α.zone))
    (e : installed P₀ p A j v w b (single j v A x) y) (d : y ≠ 0) :
    ∃ Z a, ColumnFact σ Δ (idx+α.nodes) α.zone s j Z a ∧
    KernelLine (oddMatrix (form (A₀.trans (liftAt A j v h))) Z (tipForm (A₀.trans (liftAt A j v h)) j)) (oddVector (form (A₀.trans (liftAt A j v h))) Z (tipForm (A₀.trans (liftAt A j v h)) j)) := by
  obtain ⟨ρ',Z,q,P₁,A₁,B,E,X,a₁,tape,buf,showing⟩ := m₀
  obtain ⟨J,co,dis⟩ := pre.room
  have t := odd_twist Z o
  have u : y ∈ Submodule.span F (stars F j α.zone) := by
    rw [← f.span]; exact Submodule.subset_span ⟨_,_,_,e⟩
  obtain ⟨Y,k,hk,n,c⟩ := a₁.step.start (h:=h) a₁.away o t legal g (f.bound e).1 u held d
  have old := isolated (h:=h) held off small
  have remote := n.remote old.remote a₁.step.frame.remote a₁.step.belongs held hk
  exact ⟨Z,a₁.columnFact sp pre.spin co dis showing buf.prices req (a₁.mask ch) n c pos remote hk⟩

/-! Simultaneously orient the chosen columns and collect their kernel lines. -/
theorem Kept.measure {κ : Archive F I} {c₁ : Upper I} (c : Kept (Annotated κ σ Δ) r o c₁ ρ π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (h₀ : P₀ w b x y) (e : y ≠ 0)
    (ch : Chose Δ c₁.zone A₀ x) (start : σ.Start Δ o c₁.zone π)
    (pre : Prior σ o c₁.zone C₀) : Stamped σ o C₀ c₁ ρ π p s P₀ A₀ w b x ∧
      Kept (Measured κ σ Δ) r o c₁ ρ π p s P₀ A₀ := by
  induction c generalizing w b x y C₀ with
  | @real idx α ρ π p s P₀ A₀ d =>
    obtain ⟨⟨Z,q,P₁,A₁,B,E,X,t,tape,buf,sh⟩,u⟩ := d.measure odd h₀ e ch start pre
    exact ⟨⟨ρ,Z,q,P₁,A₁,B,E,X,⟨.real t.build,t.zone,t.step,t.link,t.onto,
      t.pairs,t.price,t.balance⟩,.real tape,buf,sh⟩,.real u⟩
  | cut pos pin names v oo =>
    exact ⟨Stamped.cut pos pin names v odd start pre.shows ch h₀,.cut pos pin names v oo⟩
  | @merge idx α β ρ π p s P₀ Q₀ A₀ R g f d ih ik =>
    rcases h₀ with ⟨_,_,_,_,_,_,_,_,m,n,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b⟩ := fork_chose ch g.clean.build f.clean.build d m n
    obtain ⟨J,co,dis⟩ := pre.room
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨⟨_,_,_,_,A₁,_,_,_,a₁,t₁,z₁,q₁⟩,run₁⟩ := ih odd m (left_ne_zero_of_mul e) a
      (fun i h => start i (.inl h)) (C₀:=C₀) ⟨pre.spin,⟨_,co,left⟩,pre.shows⟩
    have nxt : Prior σ (idx+α.nodes) β.zone (C₀.trans A₁) :=
      ⟨pre.spin.chain a₁.build.operator,
        ⟨_,co.join a₁.link.fresh,Set.disjoint_union_left.mpr ⟨right,d⟩⟩,q₁⟩
    obtain ⟨⟨_,_,_,_,_,_,_,_,a₂,t₂,z₂,q₂⟩,run₂⟩ := ik odd n (right_ne_zero_of_mul e) b
      (fun i h => (z₁.away i (Set.disjoint_left.mp d.symm h)).1.trans (start i (.inr h))) nxt
    exact ⟨Stamped.fork a₁ a₂ t₁ t₂ z₁ z₂ q₂ g.clean.build.good d odd,.merge run₁ run₂ d⟩
  | @raise idx α ρ π p s P₀ A₀ l j v h A g pos held allow legal off cross small range valid req ih =>
    have u := h₀
    rcases h₀ with ⟨z,t,a,rfl,rfl⟩
    have nz : t ≠ 0 := fun d => e (show peak p A j v t = 0 by rw [d,map_zero])
    have chose := ch.child
    obtain ⟨zh,rr⟩ := ih odd a nz chose start pre
    exact ⟨zh.lift pre chose req.ready g.clean.build.operator g.clean.build.good odd
      pos held allow legal off small (valid _ pos) u e,
      .raise rr pos held allow legal off cross small range valid
        ⟨req,zh.inspect pre chose req.ready g.clean.build.operator odd
          pos held allow legal off small (valid _ pos) u e⟩⟩
  | adjust _ oldOdd eq ih =>
    obtain ⟨old,run⟩ := ih oldOdd h₀ e ch (fun i u => by
      rw [(eq i u).1]
      exact start i u) pre
    exact ⟨old.retune oldOdd eq,.adjust run oldOdd eq⟩

/-! Read the old and new support together on each exposed record. -/
theorem Kept.lineAt {κ : Archive F I} {α : Upper I} (c : Kept (Measured κ σ Δ) r o α ρ π p s P₀ A₀)
    (g : FitsInside α.full A₀ (physical K)) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    (∀ i, o ≤ i → i < o+α.nodes → κ.LineAt Δ K i) ∧
    κ.Shows (o+α.nodes) (C₀.trans A₀) := by
  induction c generalizing C₀ J with
  | real h => exact h.lineAt g pre co dis showing
  | cut => exact ⟨fun i e h => by rw [nodes] at h; omega,showing⟩
  | @merge idx α β ρ π p s P₀ Q₀ A₀ R l r d ih ik =>
    have ga := l.clean.build
    have gb := r.clean.build
    obtain ⟨a,b⟩ := g.join ga.confined gb.confined d
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨v,t⟩ := ih a pre co left showing
    obtain ⟨w,u⟩ := ik b (pre.chain ga.operator)
      (co.join ga.confined) (Set.disjoint_union_left.mpr ⟨right,d⟩) t
    rw [nodes,← Nat.add_assoc]
    refine ⟨fun i lo hi => ?_,u⟩
    by_cases h : i < idx+α.nodes
    · exact v i lo h
    exact w i (not_lt.mp h) hi
  | @raise idx α ρ π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    have a := d.clean.build
    obtain ⟨w,t⟩ := ih (a.down g cross) pre co dis showing
    have x := isolated (h:=h) u off small
    obtain ⟨b,z⟩ := req.step.old.compute a.operator a.confined co pre dis t x.remote u
    rw [nodes,← Nat.add_assoc]
    refine ⟨fun i lo hi => ?_,b⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with m|rfl
    · exact w i lo m
    obtain ⟨Z,a₁,f,line⟩ := req.fact
    let U := A₀.trans (liftAt A j v h)
    have eq := local_odd (f:=tipForm U j) (A₀:=U) (K:=K)
      (fun i e j f => g i j ⟨e,f⟩) f.exactSet
    exact ⟨Z,_,_,f.nodup,fun i => (f.exactSet i).trans
      (and_congr_left' (req.step.old.area _).symm),z,eq ▸ line⟩
  | adjust _ _ _ ih => exact ih g pre co dis showing

theorem Kept.point {κ : Archive F I} {α : Upper I} (c : Kept (Measured κ σ Δ) r o α ρ π p s P₀ A₀)
    (lo : o ≤ o') (hi : o' < o + α.nodes) (eq : ∀ i ∈ α.zone, s i = t i) :
    ∃ j a, Point κ σ Δ t o' j a := by
  induction c with
  | real h => exact h.point lo hi eq
  | cut => rw [nodes] at hi; omega
  | @merge idx α β ρ π p s P₀ Q₀ A₀ R g f d ih ik =>
    rw [nodes,← Nat.add_assoc] at hi
    by_cases m : o' < idx + α.nodes
    · exact ih lo m (fun i h => eq i (.inl h))
    · exact ik (le_of_not_gt m) hi (fun i h => eq i (.inr h))
  | @raise idx α ρ π p s P₀ A₀ l j v h A g pos held allow legal off cross small range valid req ih =>
    rw [nodes,← Nat.add_assoc] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with m|rfl
    · exact ih lo m eq
    · exact ⟨j,req.point pos held h small eq⟩
  | adjust _ _ b ih => exact ih lo hi (fun i h => (b i h).2.2.1.trans (eq i h))

/-! A selected nonzero response supplies every local column certificate. -/
section
open NR53.Postorder
variable {j₀ : NR53.Postorder.Job F} {e : I ≃ Fin j₀.width}

theorem Attached.survey (d : Attached j₀ e r c ρ π p s P₀ A₀ A Δ)
    (h₀ : P₀ w b x y) (v : y ≠ 0) (ch : Chose Δ c.zone A₀ x)
    (uniq : Z.Nodup) (m : ∀ i, i ∈ Z ↔ i ∈ Δ) :
    Survey j₀ e s π (forestForm A A₀) Z := by
  have t : Δ = {i | i ∈ Z} := Set.ext (fun i => (m i).symm)
  subst Δ
  let σ₀ := j₀.session e
  have pre : Prior σ₀ 0 c.zone (.refl _ _) :=
    ⟨fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,σ₀.first⟩
  have k := d.tape.annotated d.cross (d.readable.feed d.masks)
  have a := (k.measure d.odd h₀ v ch (d.readable.initial _) pre).2
  have q := d.tape.taped.span
  rw [zero_add,← d.length] at q
  refine ⟨⟨_,q⟩,d.readable,uniq,?_,?_⟩
  · intro i h
    exact (a.lineAt (d.tape.clean.build.surface d.cross) (fun z => ⟨z,fun _ => rfl⟩)
      (confined_id _ ∅) (Set.empty_disjoint _) (j₀.archive e).first).1 i (Nat.zero_le i)
      (by rw [zero_add,← d.length];exact h)
  intro i h
  exact a.point (Nat.zero_le i) (by rw [zero_add,← d.length];exact h) (fun _ _ => rfl)

end

end Upper

end NR53.Wedge.Spin.Deferred
