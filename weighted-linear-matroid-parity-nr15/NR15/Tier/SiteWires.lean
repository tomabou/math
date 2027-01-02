import NR15.Tier.Site
/-! Restriction of the global computed form to one top component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR15.Tier.Wire.Reader (run Computed Source)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}

namespace Site
variable (a : Site x X ρ j f)
include a

theorem listed :
    Lists (owns x) (Print.file X).1 (slots x) := by
  have b : Deal.file x = Print.file X := a.view.file
  change Lists (owns x) _ (enumerate (owns x) (Deal.file x).1)
  rw [b]
  exact enumerate_spec _ _

def index (a : Site x X ρ j f) : Fin (slots x).1 ↪ Fin (Print.file X).1 :=
  ⟨fun i => ⟨(slots x).2 i.val,(a.listed.valid _ i.isLt).1⟩,
    fun i k t => Fin.ext (a.listed.inject _ i.isLt _ k.isLt (congrArg Fin.val t))⟩

theorem chosen (i : Fin (Print.file X).1) :
    i ∈ Set.range a.index ↔ owns x i.val = true := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (a.listed.valid _ k.isLt).2
  intro b
  obtain ⟨k,m,t⟩ := a.listed.all _ i.isLt b
  exact ⟨⟨k,m⟩,Fin.ext t⟩

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Bands.Key n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {d : Fin (directory X).1 ≃ E}

theorem owns_slot (c : Print.Effective X T D g ρ M) (b : Print.Full X g d)
    (i : Fin (directory X).1) :
    owns x i.castSucc.val = true ↔ currentPin n X (g (d i)).2 = j := by
  have l : Deal.file x = Print.file X := a.view.file
  have e : board x = X := congrArg (fun v => v.2.1) l
  have q : i.castSucc.val + 1 ≠ (Print.file X).1 := (Nat.succ_lt_succ i.isLt).ne
  have m : Print.pivot (Print.file X) i.castSucc.val = (g (d i)).2.val := (b i).name c.sound
  rw [owns,l,decide_eq_false_iff_not.mpr q,Bool.false_or,decide_eq_true_eq,m,owner,e,a.root,
    c.sound.own,Fin.val_inj]

theorem wires (c : Print.Effective X T D g ρ M) :
    ∃ d : Fin (slots x).1 ↪ Option E, Sector.Owned T (currentPin n X) j f d ∧
      Sector.Codes X g d (slots x).2 := by
  obtain ⟨d,b⟩ := c.listed
  let v := a.index.trans (Print.order d).toEmbedding
  have t (i : Fin ((directory X).1+1)) :
      Print.order d i ∈ Set.range v ↔ owns x i.val = true := by
    apply Iff.trans _ (a.chosen i)
    constructor
    · rintro ⟨k,e⟩
      exact ⟨k,(Print.order d).injective e⟩
    rintro ⟨k,rfl⟩
    exact ⟨k,rfl⟩
  refine ⟨v,⟨a.original,?_,?_⟩,⟨d,a.index,b,fun _ => rfl,fun _ => rfl⟩⟩
  · intro e
    obtain ⟨i,rfl⟩ := d.surjective e
    rw [c.reg.anchor,← a.owns_slot c b i,← t,Print.order_cast]
  rw [← Print.order_last d,t,owns]
  have y : (Fin.last (directory X).1).val + 1 = (Deal.file x).1 :=
    (congrArg Prod.fst a.view.file).symm
  rw [y,decide_eq_true_eq.mpr rfl,Bool.true_or]

theorem wire_bound (c : Print.Effective X T D g ρ M) :
    (slots x).1 ≤ 4*rows x+3 := by
  obtain ⟨_,q,_⟩ := a.wires c
  rw [← a.total]
  exact Sector.owned_count q (c.sound.order.parts _ a.home) c.reg

end Site
end NR15.Tier.Deal
