import NR15.Root.Marker

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR53.Skew
open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

theorem get_arm (a : M = P₁ ++ e :: Q₁)
    (p : Fin (assemble x w v η L i M H).length) (h : p.val = L.length+P₁.length) :
    emitted (assemble x w v η L i M H) p = route (compute x w v) e.1 := by
  subst M
  rw [emitted,List.get_eq_getElem]
  simp only [h,assemble,Sheet.sequence,List.getElem_map]
  rw [List.getElem_append_right (Nat.le_add_right ..)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simp)]
  simp [raises,List.getElem_append_right]

variable (s₀ : Slot K owner f ρ heavy R V X D v η x J y L i j z₀ M J₂ w H k₀)
    (e₀ : Marker X D x y z₀ i j L M τ)
local notation "W" => assemble x w v η L i M H
include s₀

theorem live_axis (h : y.link i ∈ z₀.lead) : v (y.link i) ≠ 0 := by
  intro t
  have s := s₀.place.domain.visible (η:=η) s₀.site.finish.script s₀.place.full
    s₀.place.cap h s₀.site.receiver
  apply s
  rw [t]
  exact Submodule.zero_mem _

theorem raw_stamp (a : M = P₁ ++ e :: Q₁)
    (p : Fin (W).length) (h : p.val = L.length+P₁.length)
    (g : ∀ θ : ℕ → F, Listens y z₀ θ → Signal x D j θ →
      Stops θ P₁ ∧ route θ e.1 = θ j ∧ Stops θ Q₁) :
    emitted W p k₀ = 1 := by
  rw [get_arm a p h,← pointwise]
  have m := (s₀.site.finish.append s₀.rest).script.grow
  have t := s₀.site.issued.signal m s₀.tag
  rw [(g _ (((m.listens _).prefix s₀.rest.ext).suffix s₀.site.prior.ext) t).2.1,
    s₀.site.issued.start s₀.site.candidate]
  simp [profile,s₀.tag.root,axis]

theorem raw_correction (p : Fin (W).length) (a : M = P₁ ++ e :: Q₁)
    (h : p.val = L.length+P₁.length)
    (g : ∀ θ : ℕ → F, Listens y z₀ θ →
      route θ e.1 = θ j + τ.2 * θ (y.link i)) :
    emitted W p = axis F k₀ + τ.2 • v (y.link i) := by
  rw [get_arm a p h]
  have m := (s₀.site.finish.append s₀.rest).script.grow
  ext k
  have b := g _ (((m.listens (profile v k)).prefix s₀.rest.ext).suffix s₀.site.prior.ext)
  rw [pointwise,s₀.site.issued.start s₀.site.candidate,
    s₀.site.issued.start (mem_union_left D s₀.site.receiver)] at b
  simpa [profile,s₀.tag.root] using b

end NR15.Root.Loom
