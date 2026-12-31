import NR53.CableEntry

/-! P.15. Read the complete column at the new node of a stamped subtree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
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
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}
variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

set_option maxHeartbeats 1700000 in
theorem Stamped.inspect {idx : ℕ}
    (m₀ : Stamped σ idx C₀ α π p s P₀ A₀ w b x)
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
  obtain ⟨Z,q,P₁,A₁,B,E,X,a₁,tape,buf,showing⟩ := m₀
  obtain ⟨J,co,dis⟩ := pre.room
  have t := odd_twist Z o
  have u : y ∈ Submodule.span F (stars F j α.zone) := by
    rw [← f.span]; exact Submodule.subset_span ⟨_,_,_,e⟩
  obtain ⟨Y,k,hk,n,c⟩ := a₁.step.start (h:=h) a₁.away o t legal g (f.bound e).1 u held d
  have old := isolated (h:=h) held off small
  have remote := n.remote old.remote a₁.step.frame.remote a₁.step.belongs held hk
  exact ⟨Z,a₁.columnFact sp pre.spin co dis showing buf.prices req (a₁.mask ch) n c pos remote hk⟩

/-! P.15. Simultaneous induction for the transformed subtree and all full column certificates. -/
set_option maxHeartbeats 2100000 in
theorem Kept.measure (c : Kept (Annotated κ σ Δ) r o α π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (h₀ : P₀ w b x y) (e : y ≠ 0)
    (ch : Chose Δ α.zone A₀ x) (start : σ.Start Δ o α.zone π)
    (pre : Prior σ o α.zone C₀) : Stamped σ o C₀ α π p s P₀ A₀ w b x ∧
      Kept (Measured κ σ Δ) r o α π p s P₀ A₀ := by
  induction c generalizing w b x y C₀ with
  | void =>
    refine And.intro ?_ .void
    rcases h₀ with ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨[],_,_,.refl _ _,.refl _ _,.refl _ _,[],
      ⟨.void,fun _ _ => rfl,id_block _ _ _ _,Link.id ∅ [] (by simp) List.nodup_nil,
        ?_,trivial,rfl,rfl⟩,.void,⟨fun _ h => h.elim,fun _ _ => ⟨rfl,Iff.rfl⟩⟩,pre.shows⟩
    exact Submodule.map_id _
  | pair ne v t => exact ⟨Stamped.pair odd ne v start pre.shows ch h₀,.pair ne v t⟩
  | @merge idx α β π p s P₀ Q₀ A₀ R g f d ih ik =>
    rcases h₀ with ⟨_,_,_,_,_,_,_,_,m,n,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b⟩ := ch.fork g.clean.built f.clean.built d m n
    obtain ⟨J,co,dis⟩ := pre.room
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨⟨_,_,_,A₁,_,_,_,a₁,t₁,z₁,q₁⟩,run₁⟩ := ih odd m (left_ne_zero_of_mul e) a
      (fun i h => start i (.inl h)) (C₀:=C₀) ⟨pre.spin,⟨_,co,left⟩,pre.shows⟩
    have nxt : Prior σ (idx+α.nodes) β.zone (C₀.trans A₁) :=
      ⟨pre.spin.chain a₁.build.operator,
        ⟨_,co.join a₁.link.fresh,Set.disjoint_union_left.mpr ⟨right,d⟩⟩,q₁⟩
    obtain ⟨⟨_,_,_,_,_,_,_,a₂,t₂,z₂,q₂⟩,run₂⟩ := ik odd n (right_ne_zero_of_mul e) b
      (fun i h => (z₁.away i (Set.disjoint_left.mp d.symm h)).1.trans (start i (.inr h))) nxt
    exact ⟨Stamped.fork a₁ a₂ t₁ t₂ z₁ z₂ q₂ g.clean.built.good d odd,.merge run₁ run₂ d⟩
  | @raise idx α π p s P₀ A₀ l j v h A g pos held allow legal off cross small range valid req ih =>
    have u := h₀
    rcases h₀ with ⟨z,t,a,rfl,rfl⟩
    have nz : t ≠ 0 := fun d => e (show peak p A j v t = 0 by rw [d,map_zero])
    have chose := ch.child
    obtain ⟨zh,rr⟩ := ih odd a nz chose start pre
    exact ⟨zh.lift pre chose req.ready g.clean.built.operator g.clean.built.good odd
      pos held allow legal off small (valid _ pos) u e,
      .raise rr pos held allow legal off cross small range valid
        ⟨req,zh.inspect pre chose req.ready g.clean.built.operator odd
          pos held allow legal off small (valid _ pos) u e⟩⟩
  | adjust _ oldOdd eq ih =>
    obtain ⟨old,run⟩ := ih oldOdd h₀ e ch (fun i u => by
      rw [(eq i u).1]
      exact start i u) pre
    exact ⟨old.retune oldOdd eq,.adjust run oldOdd eq⟩

end Spin

end NR53.Wedge
