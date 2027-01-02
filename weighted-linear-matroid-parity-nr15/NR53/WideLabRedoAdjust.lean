import NR53.WideLabRedoRequest
import NR53.WideLabTune

/-! The child operator sends the vacuum to itself. This lets the postorder inverse recover the local pin column without reconstructing the boundary support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {α β : Structure I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

section
variable (c : Frame L p s a b B G A v h E T X Y q t k)

section

include c
local notation "Ξ" => stitch B A v h E X Y
local notation "p₁" => twist Y (edge a b p)
local notation "s₁" => twist Y (edge a b s)

theorem Frame.endpoint (f : BlockStep L p s q t E T X (0+gap a b p) (0+gap a b s) x) :
    p₁ k = edge a b p b ∧ s₁ k = edge a b s b := by
  rw [c.boundary.price,c.boundary.price]
  have u : weight (edge a b p) Y = 0 := add_right_cancel (c.cost.symm.trans f.cost)
  have w : weight (edge a b s) Y = 0 := add_right_cancel (c.grade.symm.trans f.side)
  rw [u,w,sub_zero,sub_zero];exact ⟨rfl,rfl⟩

theorem Frame.read_column (z : Trace L A₀ A₁ E Z₀ X)
    (pre : Spin C₀) (co : Confined C₀ J) (dis : Disjoint J L)
    (g : Spin A₁)
    (req : Redo τ grades Δ o L (edge a b p b) (edge a b s b) l b
      ((A₀.trans (liftAt A a v h)).trans B))
    (sel : Exactly Δ L Z₀) (ok : vac (Ξ 1) ≠ 0) {M : Iso}
    (v₀ : M.toLinearMap = mat (C₀.trans A₁)) :
    ∃ r : F, r ≠ 0 ∧ ∀ i, τ.input o i = r * mat Ξ (M (axis F i)) k := by
  have same : pivot ((A₀.trans (liftAt A a v h)).trans B) Z₀ Y = A₁.trans Ξ := by
    apply LinearEquiv.ext
    intro y
    change toggle F Y (B (liftAt A a v h (A₀ ((toggle F Z₀).symm y)))) = _
    rw [z.equation];rfl
  have e := req.trial Z₀ Y k z.nodup sel c.boundary c.out
    (by rw [same,LinearEquiv.trans_apply,z.fresh.one];exact ok)
    (by rw [same];exact z.fresh.remote.chain c.remote)
  rw [same] at e
  obtain ⟨r,u,r₀⟩ := e.factor
  refine ⟨r,u,fun i => ?_⟩
  have h₁ : M (axis F i) = mat A₁ (mat C₀ (axis F i)) := by
    change M.toLinearMap _ = _
    rw [v₀,unit_mat pre co.one];rfl
  rw [r₀ i,outCol,unit_mat g z.fresh.one,h₁,ahead co dis z.fresh g c.remote c.out]
  rfl

end

/-! Use exactly the pin chosen by the adaptive solver in the normalization argument. -/
section

include c
local notation "Ξ" => stitch B A v h E X Y
local notation "p₁" => twist Y (edge a b p)
local notation "s₁" => twist Y (edge a b s)

theorem Frame.rebuild_at (r : vac (Ξ 1) ≠ 0) (e : 0 < l)
    (m : ValidAt L P q t)
    (old : ((generatedBy P).map (rewind T X).toLinearMap).map
      (peak p A a v) = Submodule.span F (stars F a L))
    (j₀ : PivotAt (middle c.spin r) q t p₁ s₁ j k l) :
    ∃ R : Op, Frame.Rebuilt Ξ P L q t p₁ s₁ j k l
      (PivotAt.rho (middle c.spin r) q j k l) R := by
  obtain ⟨i,R,v₀,u⟩ := c.rebuild r e (fun i => i = j) m old
  have : i = j := u ⟨j,rfl,j₀⟩
  subst i
  exact ⟨R,v₀⟩

set_option maxHeartbeats 1200000 in
theorem Frame.observed
    (z : Trace L A₀ A₁ E Z₀ X) (f : BlockStep L p s q t E T X (0+gap a b p) (0+gap a b s) x)
    (pre : Spin C₀) (co : Confined C₀ J) (dis : Disjoint J L)
    (g : Spin A₁) (sh : τ.Shows o (C₀.trans A₁))
    (charge : ∀ i ∈ L, τ.charge o i = q i)
    (req : Redo τ grades Δ o L (edge a b p b) (edge a b s b) l b
      ((A₀.trans (liftAt A a v h)).trans B))
    (sel : Exactly Δ L Z₀) (ok : vac (Ξ 1) ≠ 0) (pos : 0 < l) :
    let M := middle c.spin ok
    ∃ (j : I) (r : PivotAt M q t p₁ s₁ j k l),
      let N := A₁.trans (liftAt (form Ξ) j (PivotAt.rho M q j k l) r.self)
      WrittenAt τ o L (twist Z₀ π) q t l j (PivotAt.rho M q j k l) N ∧
      τ.Shows (o+1) (C₀.trans N) ∧ t j = grades o ∧ Signal τ o j := by
  obtain ⟨M,v₀,hOp⟩ := sh
  have raw := c.read_column z pre co dis g req sel ok v₀
  have eq := req.price.trans (c.endpoint f).1.symm
  obtain ⟨j,r,R,_,fav,kout,vec,step⟩ := Replace.updated τ.done.1 req.valid hOp c.spin ok
    c.filters c.total (odd_twist _ (edge_odd c.odd a b)) pos
    (fun i h => charge i (by by_contra d; exact h (c.remote.column d c.out))) eq req.time raw
  obtain ⟨d,nz,num⟩ := Replace.changed_input hOp (M:=middle c.spin ok) raw
  have good (i) (y : τ.uncut o i ≠ 0) : middle c.spin ok (axis F i) k ≠ 0 :=
    right_ne_zero_of_mul ((num i).symm.trans_ne y)
  have ins (i) (n : middle c.spin ok (axis F i) k ≠ 0) : i ∈ L := by
    by_contra d₀
    exact n (c.remote.column d₀ c.out)
  refine ⟨j,r,⟨req.valid,req.zone,req.time,eq.trans r.price.symm,charge,kout,?_,?_⟩,
    ⟨M.trans r.pivotMap,?_,step⟩,r.side.symm.trans ((c.endpoint f).2.trans req.grade.symm),
    ⟨req.valid,req.time.symm ▸ pos,kout,(num j).trans_ne (mul_ne_zero nz r.coeff),
      (charge _ (ins _ r.coeff)).trans (r.price.trans eq.symm),
      fun i h => (req.zone i).mpr (ins i (good i h)),?_⟩⟩
  · funext i
    rw [Session.vector,vec i,sub_sub_cancel]
  · intro i e f₁
    apply fav i
    refine ⟨r.flag,e.trans r.price,?_,r.pos⟩
    rw [PivotAt.rho] at f₁
    split at f₁
    · exact fun h => f₁ (by rw [h,zero_div])
    · exact (f₁ rfl).elim
  · change r.pivotMap.toLinearMap.comp M.toLinearMap =
      mat ((C₀.trans A₁).trans (liftAt _ _ _ _))
    rw [v₀,unit_mat (pre.chain g) (by rw [LinearEquiv.trans_apply,co.one,z.fresh.one]),lift_mat]
    rfl
  · intro i y
    exact eq.trans_le ((r.flag i k (good i y)).1.trans_eq (charge i (ins i (good i y))).symm)

end

end

/-! Branch records are obtained by recomputing the selected column. No choices of the existence proof become instructions. -/
def Reclaimed (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ) (C₀ : Op)
    (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (x : D) :=
  ∃ Z₀ q t P A₁ B E X, Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X ∧
    Exactly Δ α.zone Z₀ ∧ UpdatedTape τ grades o C₀ α (twist Z₀ π) q t P A₁

set_option maxHeartbeats 1200000 in
theorem Frame.printed (c : Frame α.zone p s a b B G A v h E T X Y q t k)
    (ok : vac (stitch B A v h E X Y 1) ≠ 0) (pos : 0 < l)
    (child : Built true α (twist Z₀ π) q t P A₁)
    (shade : ∀ i ∈ α.zone, twist Z₀ σ i = t i)
    (f : BlockStep α.zone p s q t E T X (0+gap a b p) (0+gap a b s) x)
    (u : Trace α.zone A₀ A₁ E Z₀ X) (cc : α.Closed Z₀)
    (hidden : ∀ i ∈ Z₀, i ∈ Ω) (cp : weight π Z₀ = γ) (cs : weight σ Z₀ = ξ)
    (old : ((generatedBy P).map (rewind T X).toLinearMap).map (peak p A a v) =
      Submodule.span F (stars F a α.zone))
    (before : Prior τ o α.zone C₀)
    (history : UpdatedTape τ grades o C₀ α (twist Z₀ π) q t P A₁)
    (req : Redo τ grades Δ (o+α.nodes) α.zone (edge a b p b) (edge a b s b) l b
      ((A₀.trans (liftAt A a v h)).trans B))
    (sel : Exactly Δ α.zone Z₀)
    (eq : generatedBy Q = Submodule.span F (stars F b α.zone)) :
    Reclaimed τ grades Δ o C₀ (.stretchBy l α) Ω π σ (stretch (edge a b p) b l) (edge a b s) γ ξ Q
      ((A₀.trans (liftAt A a v h)).trans B) (B (single a v A x)) := by
  obtain ⟨J,co,dis⟩ := before.room
  obtain ⟨j,w,save,sh,price,sg⟩ := c.observed (π:=π) u f before.spin co dis
    child.operator history.shows history.balance.prices req sel ok pos
  obtain ⟨R,n⟩ := c.rebuild_at ok pos child.good old w
  obtain ⟨U,m,g⟩ := c.parent f n
  have r := n.normalized
  let N := stitch B A v h E X Y
  let δ := PivotAt.rho (middle c.spin ok) q j k l
  refine ⟨Z₀,stretch q j l,t,installed P q (form N) j δ,
    A₁.trans (liftAt (form N) j δ r.pin),R,U,Y,
    ⟨.raise child pos n.pin r.allowed r.legal n.contacts n.supported (fun _ => r.range)
      n.valid,shade,?_,m,u.parent c n,?_,cc,hidden,cp,cs⟩,sel,history.high pos n.pin r.allowed r.legal n.contacts n.supported
      r.range n.valid save sh price sg⟩
  · apply preserve_stretched _ n.pin c.held.current
    intro i hz
    have e : i ∉ Y := fun w => hz (c.inside i w)
    simpa only [twist,ite_eq_right e] using c.away i hz
  · rw [eq,generatedBy,(n.valid _ pos).span]
    exact g

/-! Combining the saved prices, inverse and signal records on disjoint intervals. -/
theorem UpdatedTape.adjust (m : UpdatedTape τ grades o C₀ α π p s P A₁)
    (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ p i = p' i ∧ s i = s' i) :
    UpdatedTape τ grades o C₀ α π' p' s' P A₁ := by
  refine ⟨.adjust m.tape u v,⟨fun i g =>
    (m.balance.prices i g).trans (v i g).2.1,m.balance.away⟩,m.shows,?_⟩
  intro j lo hi
  obtain ⟨i,h,f,g⟩ := m.marks j lo hi
  exact ⟨i,h,(v i h).2.2.symm.trans f,g⟩

theorem UpdatedTape.join (m : UpdatedTape τ grades o C₀ α π p s P A₁)
    (w : UpdatedTape τ grades (o+α.nodes) (C₀.trans A₁) β π p s P' C₁)
    (d : Disjoint α.zone β.zone) :
    UpdatedTape τ grades o C₀ (.merge α β) π p s (combine P P') (A₁.trans C₁) := by
  refine ⟨.merge m.tape w.tape d,?_,?_,?_⟩
  · rw [Structure.nodes,← Nat.add_assoc]
    exact m.balance.join w.balance d (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [Structure.nodes,← Nat.add_assoc]
    exact w.shows
  intro j lo hi
  rw [Structure.nodes,← Nat.add_assoc] at hi
  rcases lt_or_ge j (o+α.nodes) with l|r
  · obtain ⟨i,h,f,g⟩ := m.marks j lo l
    exact ⟨i,.inl h,f,g⟩
  obtain ⟨i,h,f,g⟩ := w.marks j r hi
  exact ⟨i,.inr h,f,g⟩

theorem Reclaimed.adjust {idx : ℕ} (r : Reclaimed τ grades Δ idx C₀ α Ω π σ p s γ ξ Q A₀ x)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Reclaimed τ grades Δ idx C₀ α Ω π' σ' p' s' γ ξ Q A₀ x := by
  classical
  obtain ⟨Z₀,q,t,P,A₁,B,E,X,c,m,g⟩ := r
  let q' := fun i => if i ∈ α.zone then q i else p' i
  let t' := fun i => if i ∈ α.zone then t i else s' i
  have eq (i) (h : i ∈ α.zone) : q i = q' i ∧ t i = t' i := by simp [q',t',h]
  refine ⟨Z₀,q',t',P,A₁,B,E,X,⟨.adjust c.build (c.odd o u) ?_,?_,
    fun i h => by simp [q',t',h],
    c.step.congr (fun i h => (v i h).2.2) eq,c.link,c.onto,c.pairs,c.hidden,?_,?_⟩,m,g.adjust (c.odd o u) (fun i h => ⟨by simp [twist,(v i h).1],eq _ h⟩)⟩
  · intro i h
    exact ⟨by simp [twist,(v i h).1],eq _ h⟩
  · intro i h
    simpa only [twist,(v i h).2.1] using (c.shade i h).trans (eq _ h).2
  · exact (Rule.reweight Z₀ π' π (fun i z => (v i (c.link.subset i z)).1.symm)).trans c.price
  · exact (Rule.reweight Z₀ σ' σ (fun i z => (v i (c.link.subset i z)).2.1.symm)).trans c.balance

end NR53.Wedge.Spin.Deferred
