import NR53.WideLabUpperTapePost
import NR53.TraceWalk
import NR53.OneSidePrice
import NR53.OneSideShort

/-! The resulting packet and exposed charges belong to one physical reversal. -/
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

section
open NR53.Postorder NR53.Nested
variable {j₀ : NR53.Postorder.Job F} {e : I ≃ Fin j₀.width}
variable (d₁ : Attached j₀ e r c ρ π p s P₀ A₀ A Δ)

include d₁

theorem Attached.updated (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose Δ c.zone A₀ x) :
    ∃ ρ' Z q P₁ A₁ C H,
      Installed (j₀.session e) c ρ ρ' π p s A₀ A w b x Z W q P₁ A₁ C H ∧
      Kept (j₀.next e).Known true 0 c ρ' (twist (Z++W) π) q (twist (Z++W) s) P₁ A₁ ∧
      ∀ i ∈ c.zone, j₀.output.2.1 (e i).val = q i := by
  obtain ⟨ρ',Z,q,P₁,A₁,C,H,g⟩ :=
    d₁.known.reversed d₁.odd d₁.same d₁.legal m u h₀ a v ch (d₁.readable.initial _)
  refine ⟨ρ',Z,q,P₁,A₁,C,H,g,g.saved.again,?_⟩
  intro i t
  rw [NR53.Postorder.Job.final_charge,d₁.length]
  exact g.balanced.prices i t

end

/-! Visible contacts read from the postorder recurrence. -/
section

inductive Routed (κ : Archive F I) (recall : ℕ → Set I → Form F V → Prop) (r : Bool) :
    ℕ → Upper I → (I → I) → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | real {o : ℕ} {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (u : Spin.Routed κ recall r o α π p s P₀ A₀) :
      Routed κ recall r o (.real α) ρ π p s P₀ A₀
  | cut {o : ℕ} {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {l : ℤ} {j : I}
      (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
      (v : ∀ i ∈ α.zone, π i = p i) (odd : ∀ i, s i % 2 = 1) :
      Routed κ recall r o (.cut l α) ρ π p s (leaf F p s j α.zone) (LinearEquiv.refl _ _)
  | merge {o : ℕ} {c d₀ : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Routed κ recall r o c ρ π p s P₀ A₀) (v : Routed κ recall r (o+c.nodes) d₀ ρ π p s P₁ A₁)
      (e : Disjoint c.zone d₀.zone) :
      Routed κ recall r o (.merge c d₀) ρ π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {o : ℕ} {c : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      {l : ℤ} {j : I} {v : I → F} {h : v j = 1} {A : Form F (I → F)}
      (child : Routed κ recall r o c ρ π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ c.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ c.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ c.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j c.zone))
      (entry : κ.Known (o+c.nodes) c.zone π p s l j v (A₀.trans (liftAt A j v h)))
      (data : recall (o+c.nodes) c.zone A) :
      Routed κ recall r o (.rise l c) ρ π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {o : ℕ} {c : Upper I} {ρ ρ' : I → I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Routed κ recall r o c ρ π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ c.zone, π i = π' i ∧ p i = q i ∧ s i = t i ∧ ρ i = ρ' i) :
      Routed κ recall r o c ρ' π' q t P₀ A₀

variable {κ : Archive F I}
variable {u₀ u₁ : ℕ → Set I → Form F (I → F) → Prop}

theorem Routed.map (e : Routed κ u₀ r o c ρ π p s P₀ A₀)
    (x : ∀ a < κ.count, ∀ L A, (∀ i, κ.zone a i ↔ i ∈ L) → u₀ a L A → u₁ a L A) :
    Routed κ u₁ r o c ρ π p s P₀ A₀ := by
  induction e with
  | real d => exact .real (d.map x)
  | cut d h n v a => exact .cut d h n v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e v f g t y z l =>
    exact .raise l a b c d e v f g t y (x _ y.valid _ _ y.area z)
  | adjust _ t g y => exact .adjust y t g

theorem Routed.kept (e : Routed κ u₀ r o c ρ π p s P₀ A₀) :
    Kept κ.Known r o c ρ π p s P₀ A₀ := by
  induction e with
  | real d => exact .real d.kept
  | cut d h n v a => exact .cut d h n v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e v f g t y _ l => exact .raise l a b c d e v f g t y
  | adjust _ t g y => exact .adjust y t g

end

/-! Parity and support on the physical part and on cut leaves. -/
def FitsLeaves : Upper I → (I → ℤ) → (I → ℤ) → Prop
  | .real α, π, _ => α.EvenFees π
  | .cut _ α, π, s => (∃ i ∈ α.zone, s i ≠ -1) ∧
      (∀ i ∈ α.zone, ∀ k ∈ α.zone, π i % 2 = π k % 2) ∧
      (∀ i ∈ α.zone, ∃ k ∈ α.zone, k ≠ i)
  | .merge c d, π, s => c.FitsLeaves π s ∧ d.FitsLeaves π s
  | .rise _ c, π, s => c.FitsLeaves π s

theorem FitsLeaves.congr (g : c.FitsLeaves π s)
    (e : ∀ i ∈ c.zone, π i = π' i ∧ s i = s' i) : c.FitsLeaves π' s' := by
  induction c with
  | real α => exact Structure.EvenFees.congr g (fun i h => (e i h).1)
  | cut l α =>
    obtain ⟨⟨i,h,t⟩,k,v⟩ := g
    exact ⟨⟨i,h,((e i h).2.symm.trans_ne t)⟩,fun x a y b => by
      rw [← (e x a).1,← (e y b).1];exact k x a y b,v⟩
  | merge c d h k =>
    exact ⟨h g.1 (fun _ a => e _ (.inl a)),k g.2 (fun _ a => e _ (.inr a))⟩
  | rise _ _ h => exact h g e

theorem Build.parity (m : Build r c ρ π p s P₀ A₀) (u : c.FitsLeaves π s) :
    EvenCost P₀ := by
  induction m with
  | real d => exact d.parity u
  | @cut α ρ π p s l j _ pin _ v _ =>
    rintro _ _ _ _ (⟨rfl,_⟩|⟨i,h,q,rfl,_⟩)
    · rfl
    have e := u.2.1 i h j pin
    rw [← v _ h,← v _ pin]
    omega
  | merge _ _ _ x y =>
    rintro _ _ _ _ ⟨_,_,_,_,_,_,_,_,a,b,rfl,_⟩
    have e := x u.1 a
    have f := y u.2 b
    omega
  | raise _ _ _ _ _ _ _ _ _ x =>
    rintro _ _ _ _ ⟨_,_,e,_⟩
    exact x u e
  | adjust _ _ g x => exact x (u.congr (fun _ h => ⟨(g _ h).1.symm,(g _ h).2.2.1.symm⟩))

theorem Build.other (m : Build r c ρ π p s P₀ A₀) (u : c.FitsLeaves π s)
    (e : i ∈ c.zone) : ∃ k ∈ c.zone, k ≠ i := by
  induction m with
  | real d => exact d.other e
  | cut => exact u.2.2 i e
  | merge _ _ _ x y =>
    rcases e with a|a
    · obtain ⟨k,d,w⟩ := x u.1 a
      exact ⟨k,.inl d,w⟩
    obtain ⟨k,d,w⟩ := y u.2 a
    exact ⟨k,.inr d,w⟩
  | raise _ _ _ _ _ _ _ _ _ x => exact x u e
  | adjust _ _ g x => exact x (u.congr (fun _ h => ⟨(g _ h).1.symm,(g _ h).2.2.1.symm⟩)) e

theorem Build.ordinary (m : Build r c ρ π p s P₀ A₀) (u : c.FitsLeaves π s)
    (e : ∀ i ∈ c.zone, s i = -1) : Built r c.full π p s P₀ A₀ := by
  induction m with
  | real d => exact d
  | cut =>
    obtain ⟨i,h,f⟩ := u.1
    exact (f (e i h)).elim
  | merge _ _ d x y =>
    exact .merge (x u.1 (fun i h => e i (.inl h))) (y u.2 (fun i h => e i (.inr h))) d
  | raise _ a b c d f g h z x => exact .raise (x u e) a b c d f g h z
  | adjust _ odd g x =>
    exact .adjust (x (u.congr (fun _ h => ⟨(g _ h).1.symm,(g _ h).2.2.1.symm⟩))
      (fun i h => (g i h).2.2.1.trans (e i h))) odd (fun i h => ⟨(g i h).1,(g i h).2.1,(g i h).2.2.1⟩)

theorem Build.axis (m : Build r c ρ π p s P₀ A₀) (x : V) :
    A₀ (gen F x) = gen F (mat A₀ x) := unit_gen m.operator m.confined.one x

/-! A seen pair is internal to the corresponding visible child. -/
section
variable {κ : Archive F I} {g : ℕ → Form F (I → F)} {m : ℕ} {α₀ : Upper I}

theorem Taped.kins (e : Taped κ.Known r o α₀ ρ π p s P₀ A₀)
    (a : o ≤ m) (b : m < o+α₀.nodes) (u : κ.zone m i) (v : κ.zone m k) :
    α₀.full.together i k := by
  induction e with
  | real d => exact d.kins a b u v
  | cut => simp only [nodes] at b; omega
  | @merge o α β _ _ _ _ _ _ _ _ g f _ x y =>
    rw [nodes,← Nat.add_assoc] at b
    rcases lt_or_ge m (o+α.nodes) with t|t
    · exact .inl (x a t)
    exact .inr (y t b)
  | @raise o α _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ _ _ _ d x =>
    rw [nodes,← Nat.add_assoc] at b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with t|t
    · subst m
      exact ⟨(d.area _).mp u,(d.area _).mp v⟩
    exact Structure.member (x a t)
  | adjust _ _ _ x => exact x a b

theorem Taped.past (e : Taped κ.Known r o α₀ ρ π p s P₀ A₀)
    (d : κ.Fresh o α₀.zone) (a : i ∈ α₀.zone) (v : κ.Seen (o+α₀.nodes) i k) :
    α₀.full.together i k := by
  obtain ⟨b,t,x,y⟩ := v
  exact e.kins (le_of_not_gt fun h => d b h _ a x) t x y

theorem blank_left (d : Blank (.merge α α₀.full) H) (y : Disjoint α.zone α₀.zone)
    (g : Build r α₀ ρ π p s P₀ A₀) : Blank α (forestForm H A₀) := by
  intro i k t
  rw [forest_outside _ g.operator g.confined
    (Set.disjoint_left.mp y (Structure.member t).1)
    (Set.disjoint_left.mp y (Structure.member t).2),d _ _ (.inl t)]

theorem Taped.read_node (e : Taped κ.Known r o α₀ ρ π p s P₀ A₀)
    (d : κ.Fresh o α₀.zone) (blank : Blank (.stretchBy l α₀.full) H)
    (u : j ∈ α₀.zone) (x : Blank α₀.full A)
    (m : κ.Agrees (o+α₀.nodes) (g (o+α₀.nodes)) (A.plus (H.pull (rebase j v)))) :
    κ.Readout g (o+α₀.nodes) α₀.zone A := by
  intro i a k b
  split
  next t => exact (x i k (e.past d a t)).symm
  next t => exact (m i k t).trans (blank.at_lift u v A a b)

theorem Taped.read_root (e : Taped κ.Known r 0 α₀ ρ π p s P₀ A₀)
    (blank : Blank α₀.full H)
    (m : κ.Agrees (0+α₀.nodes) (g (0+α₀.nodes)) H) :
    κ.Readout g (0+α₀.nodes) Set.univ H := by
  intro i _ k _
  split
  next t =>
    obtain ⟨a,b,x,y⟩ := t
    exact (blank i k (e.kins (Nat.zero_le a) b x y)).symm
  next t => exact m i k t

end

/-! Recovering the physical slots from the cleaned contact matrix. -/
section
variable {κ : Archive F I} {g : ℕ → Form F (I → F)} {α₀ : Upper I}

theorem Kept.walk (e : Kept κ.Known r o α₀ ρ π p s P₀ A₀) (f : κ.Follows g)
    (d : κ.Fresh o α₀.zone) (a : Blank α₀.full H) (m : κ.Agrees o (g o) (forestForm H A₀)) :
    Routed κ (κ.Readout g) r o α₀ ρ π p s P₀ A₀ ∧
      κ.Agrees (o+α₀.nodes) (g (o+α₀.nodes)) H := by
  induction e generalizing H with
  | real h =>
    obtain ⟨y,z⟩ := h.walk f d a m
    exact ⟨.real y,z⟩
  | cut x y z t u =>
    rw [forest_base] at m
    exact ⟨.cut x y z t u,m⟩
  | @merge o α β _ _ _ _ _ _ _ _ u v t x y =>
    rw [forest_chain _ _ v.taped.built.operator v.taped.built.confined.one] at m
    obtain ⟨b,c⟩ := x (d.sub Set.subset_union_left) (blank_left (α:=α.full) a t v.taped.built) m
    obtain ⟨b',c'⟩ := y (d.next t u.taped.span) (fun _ _ h => a _ _ (.inr h)) c
    rw [nodes,← Nat.add_assoc]
    exact ⟨.merge b b' t,c'⟩
  | @raise o α ρ π p s P₀ A₀ l j v h A e pos held allow legal off cross small range all req x =>
    have r₀ := (isolated (h:=h) held off small).one
    rw [forest_chain _ _ (lift_spin _ _ _ _) r₀,forest_lift] at m
    obtain ⟨b,c⟩ := x d (a.down held v cross) m
    have q := e.taped.read_node d a held cross c
    refine ⟨.raise b pos held allow legal off cross small range all req q,?_⟩
    rw [nodes,← Nat.add_assoc,f.move req h]
    exact c.next (fun _ u _ z => e.taped.span.past d u z)
      held off small h (fun i => (req.area i).mpr)
  | adjust _ u v x =>
    obtain ⟨b,c⟩ := x d a m
    exact ⟨.adjust b u v,c⟩

theorem Kept.routes (e : Kept κ.Known r 0 α₀ ρ π p s P₀ A₀)
    (w : κ.count = α₀.nodes) (z : Blank α₀.full H) :
    Routed κ (κ.Readout (κ.motion (forestForm H A₀))) r 0 α₀ ρ π p s P₀ A₀ ∧
      κ.Readout (κ.motion (forestForm H A₀)) κ.count Set.univ H := by
  obtain ⟨b,c⟩ := e.walk (κ.follows_motion _) (by intro i h; omega) z (fun _ _ _ => rfl)
  have t := e.taped.read_root z c
  rw [zero_add,← w] at t
  exact ⟨b,t⟩

end

end Upper

end NR53.Wedge.Spin.Deferred
