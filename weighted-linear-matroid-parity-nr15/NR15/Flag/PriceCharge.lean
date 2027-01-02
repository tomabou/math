import NR15.Flag.PriceMove

/-! The count of genuinely marked side children controls every
deviation from a one-price movement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Price
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Flag.Ordered NR15.Root.Tags Pf.Tag.Setting NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {labels : C → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}

local notation "P₀" => Drain.before R p h
local notation "α₀" => Drain.before R p h (R.hub k)

variable {Q : H → Tagged F (Fin N) L} {B : Finset L}
  {u : Fin N → Fin N → F}

variable {w : z.Tops} (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    {B' : Finset L}
    (x : Leg (Recover.restore z.split q z.boss P) R.hub k B)
    (y : Leg q z.hubs.hub w B')

local notation "D₁" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)
local notation "β₀" => Drain.before R p h (z.hubs.hub w)
local notation "T₁" => Heavy.update (contact z) (trial z k) (z.hubs.hub w)
local notation "X" => response (coord F (R.hub k)) x.value
local notation "Y" => response (coord F (z.hubs.hub w)) y.value

variable {J S : Type} [Fintype S] [Fintype L]
  {small : S → C} {large : J → C}
  {hit : Prop} {d : ℤ}

include saved odd forgetful in
theorem charge [DecidableEq C] [Fintype C]
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (acct : Recover.Account q (z.boss ⁻¹' T) pay own)
    (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
    (cut : Heavy.Split o w small large)
    (inside : z.boss w = k) (present : active R h k)
    (marked : markedOn own B w)
    (t : ℤ) (trigger : hit → Touch d (β₀ + t)
      (p (R.hub k) + (t + D₁)) (α₀ + t)) :
    ∃ y : Leg q z.hubs.hub w (partID own B w),
      Bound d (β₀ + t) (weight P₀ y + t)
        (p (R.hub k) + (t + D₁)) (weight p x + (t + D₁)) (α₀ + t)
        (marks {j | z.boss j = k} own B w).card hit := by
  have sub : {i | z.boss i = k} ⊆ z.boss ⁻¹' T := by
    intro j e
    change z.boss j ∈ T
    exact (show z.boss j = k from e).symm ▸ m
  obtain ⟨_,_,_,p'⟩ := x.valid
  obtain ⟨_,_,_,H,u,e⟩ := (step saved odd forgetful snd m).back p'
  obtain ⟨U,V,value,_,degree,h₀⟩ := factored g cut old acct sub u inside marked

  let y' := response (coord F (z.hubs.hub w)) U
  have out : X = z.L₀ (T₁ V y') := by
    rw [e,h₀]
    exact read_eq z k _
  have n : y' ≠ 0 := by
    intro t
    apply x.alive
    rw [out,t,map_zero,map_zero]
  let l : Leg q z.hubs.hub w (partID own B w) := ⟨U,value,n⟩
  refine ⟨l,?_,fun _ => trigger⟩
  intro z'
  rw [z'] at degree
  obtain ⟨b,rfl⟩ := unit_side degree
  exact physical saved odd forgetful x l present out t

end NR15.Flag.Price

