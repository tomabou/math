import NR15.Root.MdShelf
import NR15.Root.MdCover
import NR15.Root.MdBinder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open scoped Classical
variable {R' : Set (Fin n)} {T₁ : Ext F (Fin n → F) →ₗ[F] F} {i j : Fin n}

open NR53.Branched.UpperFile NR53.Phys NR15.Root.Mid
variable {jq : ℕ} {log : Binder F} {bits : Fin n → Bool} {echo : Flip.Board F}
  {z : Mem ℕ} {raw : Mem Bool}
local notation "emb" => (Function.Embedding.refl (Fin n))

/-- Fixed context of the innermost frozen cut. The old history below this
level stays frozen until the current iteration releases its entire cut. -/
structure Parent (F V : Type) [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
    (n k : ℕ) (f : Fin n → Fin n → Prop) where
  base : Base V n
  axis : Fin n → Fin n
  fees : Fin n → ℤ
  pieces : V → Upper (Fin n)
  ops : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
  offers : V → FamilyOut F (Fin n)
  stream : List V
  origin : Upper (Fin n)
  hold : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
  floor : Fin n → ℤ
  bill : ℤ
  data : Saved base axis fees pieces ops offers
  pairs : ∀ g, (pieces g).full.Pairs f
  order : stream.Nodup
  all : stream.toFinset = univ
  cover : Covers pieces origin
  past : History f k origin axis fees base.side hold floor bill

namespace Parent
variable (u₀ : Parent F V n k f)

def op (D : V → Act F n) : Op := u₀.hold.trans (Ledger.chain u₀.base u₀.ops D u₀.stream)

def due (D : V → Act F n) : ℤ := u₀.bill + ∑ g, Ledger.amounts u₀.base D g

def now (c : Upper (Fin n)) (ρ : Fin n → Fin n) (π χ : Fin n → ℤ)
    (log : Binder F) (m : ℕ) (D : V → Act F n) :=
  Lineage u₀.base D ∧ Synced (.refl _) u₀.base D c ρ π χ ∧ Binder.Bound log u₀.base D m

def charge (c : Upper (Fin n)) (π : Fin n → ℤ) : Fin n → ℤ :=
  blend (.refl _) c u₀.floor π

variable {u₀}
variable (d₀ : u₀.now c ρ π χ log jq D)
include d₀

theorem historic :
    History f (k+1) c ρ π χ (u₀.op D) (u₀.charge c π) (u₀.due D) :=
  .atop u₀.data u₀.pairs d₀.1 d₀.2.1 u₀.order u₀.all u₀.cover u₀.past

theorem closeLog (n₀ : ∀ i ∈ c.hidden, z i.val = (ρ i).val)
    (b : Flip.Encodes echo (Spin.physical H) bits)
    (sign : signs bits = χ) :
    Ledger.Closing (Binder.desk log z echo) emb u₀.base D jq bits H :=
  d₀.2.2.link (by rw [sign];exact d₀.2.1) n₀ b

theorem restore {V' : Type} [Fintype V'] [DecidableEq V'] {Θ : V' → Upper (Fin n)}
    (u : Covers Θ c) (v : Covers Θ d)
    (z : ∀ i ∈ c.hidden, ρ i = φ i ∧ π i = π₁ i ∧ χ i = χ₂ i) :
    u₀.now d φ π₁ χ₂ log jq D :=
  ⟨d₀.1,synced_like u v d₀.2.1 z,d₀.2.2⟩

theorem expose {V' : Type} [Fintype V'] [DecidableEq V'] {Θ : V' → Upper (Fin n)}
    (u : Covers Θ c) (v : Fills Θ d a₁ univ) :
    u₀.now a₁ ρ (blend emb d π π₁) (blend emb d χ χ₂) log jq D ∧
    u₀.charge a₁ (blend emb d π π₁) = blend emb d (u₀.charge c π) π₁ := by
  have t : c.hidden ⊆ d.hidden := (u.hidden v.covers).subset.trans v.enclosed
  refine ⟨restore d₀ u v.covers ?_,?_⟩
  · intro i h
    rw [blend_hidden (t h),blend_hidden (t h),Function.Embedding.refl_apply]
    exact ⟨rfl,rfl,rfl⟩
  unfold charge
  rw [← blend_over t (fun i h => blend_ordinary h :
      ∀ i ∉ c.hidden, blend emb c u₀.floor π i = π i),blend_twice (u.hidden v.covers)]

theorem adjust (q : ∀ i ∈ c.hidden, ρ i = φ i ∧ π i = π₁ i ∧ χ i = χ₂ i) :
    u₀.now c φ π₁ χ₂ log jq D := ⟨d₀.1,d₀.2.1.agree q,d₀.2.2⟩

theorem clear (q : c.hidden ⊆ R') :
    u₀.now c ρ (zeroAt R' π) χ log jq D ∧ u₀.charge c (zeroAt R' π) = zeroAt R' (u₀.charge c π) := by
  refine ⟨adjust d₀ (fun i h => ⟨rfl,(zeroAt_in (q h)).symm,rfl⟩),?_⟩
  unfold charge
  funext i
  by_cases r : i ∈ c.hidden
  · rw [zeroAt_in (q r),blend_hidden r,blend_hidden r]
  simp [zeroAt,blend_ordinary r]

theorem after (sig : Signal c ρ φ π χ T₁ T Y W H)
    (rep : Branched.Represents A J S a (T₁.comp (u₀.op D).toLinearMap))
    (sub : S' ⊆ S)
    (vis : ∀ i, i ∈ a.used V₀ S' ↔ i ∈ Y++W ∧ i ∉ c.hidden)
    (names : ∀ i ∈ c.hidden, z i.val = (φ i).val)
    (form : Flip.Encodes echo (Spin.physical H) bits)
    (tone : signs bits = twist (Y++W) χ) :
    ∃ D', u₀.now c φ (twist (Y++W) π) (signs bits)
      (Binder.modify (log,z,echo)) (jq+1) D' ∧
      Change emb u₀.base D D' H Y ∧
      Branched.Represents A (J ∆ V₀) S' (a.restrict sub)
        (T.comp (u₀.op D').toLinearMap) ∧
      u₀.charge c (twist (Y++W) π) = twist (a.used V₀ S') (u₀.charge c π) ∧
      weight π (Y++W) = u₀.due D' - u₀.due D + weight (u₀.charge c π) (a.used V₀ S') := by
  have off : Commutes c.hidden u₀.hold := fun X m =>
    u₀.past.commute X (fun i g t => m i g (u₀.cover.below u₀.data.zone d₀.2.1 t))
  obtain ⟨D',act,path',sync,rep'⟩ := sig.advance u₀.data.off u₀.order
    (fun g => List.mem_toFinset.mp (by rw [u₀.all];exact mem_univ _)) d₀.2.1 d₀.1 off rep sub vis
  refine ⟨D',⟨path',by rw [tone];exact sync,d₀.2.2.changed act sync names form⟩,
    act,rep',Ledger.blend_rotate vis,?_⟩
  rw [due,due,add_sub_add_left_eq_sub]
  exact act.total_cost d₀.2.1 sync.valid u₀.order (by
    ext g; simp only [List.mem_toFinset, mem_univ, iff_true]
    exact List.mem_toFinset.mp (by rw [u₀.all];exact mem_univ _)) sig.nodup sig.outside (a.fresh _ _) vis _

end Parent


variable {u₀ : Parent F V n k (mates a)} {x : Ext F (Fin n → F)} {w₀ b₀ : ℤ}
  {r' : Fin n → Fin n} {y₀ : Shelf F}

theorem switched_sign (bits : Fin n → Bool) (Y : List (Fin n)) :
    signs (switched bits Y) = twist Y (signs bits) := by
  funext i
  by_cases h : i ∈ Y <;> cases e : bits i <;> simp [switched,twist,signs,e,h]

theorem Parent.press (sig : Signal c ρ φ π χ (scalarRow (forestForm M A₀))
      (scalarRow (forestForm N A₁)) Y W H)
    (s : Scene A w L J a c ρ π τ χ Q A₀ M (u₀.op D) (u₀.charge c π))
    (pre : u₀.now c ρ π χ log jq D) (sub : S' ⊆ S)
    (units : ∀ i, i ∈ W ↔ i ∈ a.cuts S') (inner : ∀ i ∈ Y, i ∈ c.zone)
    (out : ∀ i ∉ c.zone, p₂ i = twist W τ i)
    (stored : Shelf.Ok y₀ c r' φ (twist (Y++W) π) p₂ bits Q' A₁ N)
    (form : Flip.Encodes echo (Spin.physical H) bits)
    (tone : signs bits = twist (Y++W) χ) :
    ∃ D', u₀.now c φ (twist (Y++W) π) (signs bits)
        (Binder.modify (log,y₀.owner,echo)) (jq+1) D' ∧
      Change emb u₀.base D D' H Y ∧
      Scene A w L (J ∆ project a c Y) (a.restrict sub) c φ
        (twist (Y++W) π) p₂ (signs bits) Q' A₁ N (u₀.op D') (u₀.charge c (twist (Y++W) π)) ∧
      account w L (J ∆ project a c Y) S' (u₀.due D') =
        account w L J S (u₀.due D) + weight π (Y++W) := by
  have vis := s.space.projected sig.separate sig.changes inner units
  have names (i : Fin n) (g : i ∈ c.hidden) :
      y₀.owner i.val = (φ i).val :=
    (stored.names i).trans (congrArg Fin.val (Refill.same_hidden stored.labels g))
  obtain ⟨D',act,neq,p,eq,m⟩ := Parent.after pre sig s.real sub vis names form tone
  refine ⟨D',act,neq,⟨s.space.restrict sub,stored.tape.clean.build,sign_odd _,
    stored.uniform,stored.direct,?_,?_,p⟩,balance s.prices sub m⟩
  · intro i h
    simp only [out i h,twist,s.outside i h,List.mem_append,mt (inner i) h,false_or]
  rw [eq]
  exact s.prices.pivot _ sub

theorem Parent.act (s : Scene A w L J a c ρ π τ (signs bits) Q A₀ M
      (u₀.op D) (u₀.charge c π))
    (pre : u₀.now c ρ π (signs bits) log jq D) (sub : S' ⊆ S)
    (z : Upper.Reversal c ρ φ π τ (signs bits) A₀ M w₀ b₀ x Y W p₂ Q' A₁ N H)
    (out : ∀ i ∉ c.zone, p₂ i = twist W τ i)
    (stored : Shelf.Ok y₀ c r' φ (twist (Y++W) π) p₂ (switched bits (Y++W)) Q' A₁ N)
    (form : Flip.Encodes echo (Spin.physical H) (switched bits (Y++W)))
    (nz : vac (M.C (term F W.reverse * x)) ≠ 0)
    (units : ∀ i, i ∈ W ↔ i ∈ a.cuts S') (tight : w₀ + weight τ W = 0) :
    ∃ D', u₀.now c φ (twist (Y++W) π) (signs (switched bits (Y++W)))
        (Binder.modify (log,y₀.owner,echo)) (jq+1) D' ∧
      Change emb u₀.base D D' H Y ∧
      Scene A w L (J ∆ project a c Y) (a.restrict sub) c φ
        (twist (Y++W) π) p₂ (signs (switched bits (Y++W))) Q' A₁ N
        (u₀.op D') (u₀.charge c (twist (Y++W) π)) ∧
      account w L (J ∆ project a c Y) S' (u₀.due D') =
        account w L J S (u₀.due D) := by
  have w (i : Fin n) (h : i ∈ W) : i ∉ c.zone := s.space.out S' i ((units i).mp h)
  have sig := signal_of_reverse s.build z nz w
  have e : weight π (Y++W) = 0 := by
    rw [BlockStep.append_cost,z.price,← Rule.reweight (p:=τ) (q:=π) W (fun i f => s.outside i (w i f))]
    exact tight
  obtain ⟨D',a,b,y,k⟩ := Parent.press sig s pre sub units z.subset out stored form
    (switched_sign _ _)
  exact ⟨D',a,b,y,by rwa [e,add_zero] at k⟩

end NR53.Wedge.Spin.Deferred.Nested
