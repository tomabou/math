import NR15.Root.MdSoundTrim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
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

variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}

open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

variable {gate : Set I → Prop}

open NR15.Tier.Track NR15.Height
variable {Ξ : Set I}


theorem Resonator.louder (m : Resonator gate Δ τ grades o C₀ α ρ π q t P A₁)
    (pos : 0 < l) (held : a ∈ α.zone) (allow : Allowed q t a v)
    (legal : Legal q t A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ α.zone, v i = 0) (width : ∀ i, v i ≠ 0 → q i - q a < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch q a m) t
      (installed P q A a v) (stars F a α.zone))
    (z : WrittenAt τ (o+α.nodes) α.zone π q t l a v (A₁.trans (liftAt A a v h)))
    (sh : τ.Shows (o+α.nodes+1) (C₀.trans (A₁.trans (liftAt A a v h))))
    (b : t a = grades (o+α.nodes)) (sg : Spin.Signal τ (o+α.nodes) a)
    (test : gate α.zone → Echo Δ α.zone π (stretch q a l) 0 (A₁.trans (liftAt A a v h))) :
    Resonator gate Δ τ grades o C₀ (.rise l α) ρ π (stretch q a l) t
      (installed P q A a v) (A₁.trans (liftAt A a v h)) := by
  refine ⟨.raise m.tape pos held allow legal off small (fun _ => width) all ⟨z,test⟩,?_,?_,?_⟩
  · rw [Upper.nodes,← Nat.add_assoc];exact m.balance.rise z
  · rw [Upper.nodes,← Nat.add_assoc];exact sh
  intro i hi he
  rw [Upper.nodes,← Nat.add_assoc] at he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with r|rfl
  · exact m.marks _ hi r
  · exact ⟨a,held,b,sg⟩

def Repeated (gate : Set I → Prop) (Ξ : Set I) (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ) (C₀ : Op)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (x : D) :=
  ∃ ρ' Z₀ q t P A₁ B E X, Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X ∧
    Exactly Δ α.zone Z₀ ∧ Resonator gate Ξ τ grades o C₀ α ρ' (twist Z₀ π) q t P A₁

set_option maxHeartbeats 1200000 in
theorem _root_.NR53.Wedge.Spin.Deferred.Frame.voiced (c : Frame α.zone p s a b B G A v h E T X Y q t k)
    (ok : vac (stitch B A v h E X Y 1) ≠ 0) (pos : 0 < l)
    (child : Upper.Build true α ρ' (twist Z₀ π) q t P A₁)
    (shade : ∀ i ∈ α.zone, twist Z₀ σ i = t i)
    (f : BlockStep α.zone p s q t E T X (0+gap a b p) (0+gap a b s) x)
    (u : Trace α.zone A₀ A₁ E Z₀ X) (cc : α.Changed ρ ρ' Z₀)
    (hidden : ∀ i ∈ Z₀, i ∈ Ω) (cp : weight π Z₀ = γ) (cs : weight σ Z₀ = ξ)
    (old : ((generatedBy P).map (rewind T X).toLinearMap).map (Spin.peak p A a v) =
      Submodule.span F (stars F a α.zone))
    (before : Prior τ o α.zone C₀)
    (history : Resonator gate Ξ τ grades o C₀ α ρ' (twist Z₀ π) q t P A₁)
    (req : Redo τ grades Δ (o+α.nodes) α.zone (edge a b p b) (edge a b s b) l b
      ((A₀.trans (liftAt A a v h)).trans B))
    (sel : Exactly Δ α.zone Z₀)
    (can : gate α.zone → ∀ i ∈ Ω, False)
    (more : gate α.zone → ((A₀.trans (liftAt A a v h)).trans B) 1 = 1 ∧
      Echo Ξ α.zone π (stretch (edge a b p) b l) 0 ((A₀.trans (liftAt A a v h)).trans B))
    (eq : generatedBy Q = Submodule.span F (stars F b α.zone)) :
    Repeated gate Ξ τ grades Δ o C₀ (.rise l α) ρ Ω π σ (stretch (edge a b p) b l) (edge a b s) γ ξ Q
      ((A₀.trans (liftAt A a v h)).trans B) (B (single a v A x)) := by
  obtain ⟨J,co,dis⟩ := before.room
  obtain ⟨j,w,save,sh,price,sg⟩ := c.observed (π:=π) u f before.spin co dis
    child.operator history.shows history.balance.prices req sel ok pos
  obtain ⟨R,n⟩ := c.rebuild_at ok pos child.good old w
  obtain ⟨U,m,g⟩ := c.parent f n
  have r := n.normalized
  let N := stitch B A v h E X Y
  let δ := PivotAt.rho (middle c.spin ok) q j k l
  have re : Replacement (.rise l α) ρ ρ' Ω π σ (stretch (edge a b p) b l) (edge a b s)
      γ ξ Q ((A₀.trans (liftAt A a v h)).trans B) (B (single a v A x)) Z₀
      (stretch q j l) t (installed P q (form N) j δ) (A₁.trans (liftAt (form N) j δ r.pin)) R U Y := by
    refine ⟨.raise child pos n.pin r.allowed r.legal n.contacts n.supported (fun _ => r.range)
      n.valid,shade,?_,m,u.parent c n,?_,cc,hidden,cp,cs⟩
    · apply preserve_stretched _ n.pin c.held.current
      intro i hz
      have e : i ∉ Y := fun w => hz (c.inside i w)
      simpa only [twist,ite_eq_right e] using c.away i hz
    · rw [eq,generatedBy,(n.valid _ pos).span]
      exact g
  exact ⟨ρ',Z₀,_,_,_,_,R,U,Y,re,sel,history.louder pos n.pin r.allowed r.legal n.contacts
    n.supported r.range n.valid save sh price sg
    (fun h => re.heldEcho (more h).1 (can h) (more h).2)⟩

end NR53.Wedge.Spin.Deferred.Nested
