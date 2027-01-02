import NR15.Root.TFAdvance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable (val : Valid K h f ρ G e χ p x)
    (h₀ : inked K h ρ e χ p x.2.1 L u)

theorem cash {P : Leads F} {W : Sequence I F} {r : I → I → F}
    (v : Tendered K h f ρ G e χ p a P W r y)
    (c : P.1.1 ≤ Loom.quota G*(2*d)) (b : P.2.1 ≤ darkQuota χ G*(2*d)) :
    Issued K h f ρ G e χ p a d y := by
  have z := v.sizes
  have s := Nat.mul_le_mul_right (2*d) (show Loom.quota G ≤ sz from Nat.sub_le ..)
  have u := Nat.mul_le_mul_right (2*d)
    (show darkQuota χ G ≤ (dark χ univ).card from Nat.sub_le ..)
  refine ⟨⟨_,_,v.accepted,v.valid⟩,z.total.trans ?_,z.restricted.trans ?_,
    z.short.trans ?_,z.block.trans ?_,z.extra,z.dark⟩
  all_goals unfold steps; nlinarith

def terminal (χ : I → Bool) (G : Finset I) (d : ℕ) :=
  (2*d+1+1600*(logFactor (Fintype.card I+1)+4+1))*mass G χ

variable (list₀ : Partition.Listed K h e χ p n univ L ∅ A)
   (ready : Seat.Ready e f L G x.2.2.1 x.2.2.2)
   (last : carries G χ d ∅ u)
include val h₀ list₀ ready last

theorem completed :
    ∃ y, Nest.Work (machine F) (set x A L.length u) y (terminal χ G d) ∧
      Issued K h f ρ G e χ p x.2.1 d y := by
  obtain ⟨y,t,h₁⟩ := h₀
  have a := le_trans (Nat.le_add_right ..) last.1
  have b := le_trans (Nat.le_add_right ..) last.2
  obtain ⟨q,w⟩ := Seat.tone val.shade val.charge
  obtain ⟨z,B,r,k,v⟩ := enter_ok val.stars val.fill h₁ t list₀.order val.pin w val.grade
    val.priced val.stored ready val.probe a b
  have m : (machine F).done (set x A L.length u) = true :=
    decide_eq_true list₀.coded.1.le
  exact ⟨z,.halt m (answer_job k),cash v a b⟩

end NR15.Root.TF
