import NR15.Root.Stretch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Booth
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

variable (s : Framed w) (v₀ : Spotted w K f) (p₀ : Painted w K f χ price a)

variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)}
open DNS.Spine

variable (b₀ : Stretch w a b Z)

include b₀ s
theorem Stretch.panel (p : Copies (traces K (Z.map Prod.fst))) (f g : I → F) :
    Net.Panel K (w.V K f) (w.columns K f g) (w.driver K f g) w.label
      (w.R K f) (range a) Z w.ptr := by
  refine ⟨⟨b₀.order,?_,fun t m => s.all (b₀.transit m),
    fun t m => b₀.link (b₀.first _ m) (b₀.vector _ m) g,
    fun t m => b₀.row m,b₀.label,?_,?_,?_⟩,b₀.sub s,?_,
    fun t m => b₀.link (b₀.second _ m) (b₀.other _ m) g,?_,?_⟩
  · intro t m j n
    exact (mem_range.mp n).trans_le (mem_Ico.mp (b₀.index m)).1
  · intro t m _ n
    exact b₀.vanish (b₀.first _ m) g (mem_Ico.mp (b₀.index n)).1
  · intro t m j n
    have p := (mem_Ico.mp (b₀.index m)).1
    have q := (s.starts _ (s.pegs (mem_inter.mp n).2)).2.2
    have u := mem_range.mp (mem_inter.mp n).1
    have v := b₀.min
    unfold Rack.columns Sheet.input
    rw [Function.update_of_ne (show t.2 ≠ 1 by omega)]
    change w.baseRow K f j t.2 = _
    by_contra e
    rcases Rack.support e with h|⟨_,h⟩ <;> omega
  · intro t m t' n
    rw [b₀.row m,b₀.row n]
    exact p _ (b₀.trace m) _ (b₀.trace n)
  · intro i n j _ d
    exact (mem_range.mp n).trans_le (le_of_not_gt (mt mem_range.mpr d))
  · intro t m j n
    exact b₀.vanish (b₀.first _ m) g (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp n).2))
  intro t m j n
  exact b₀.vanish (b₀.second _ m) g (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp n).2))

theorem Stretch.named :
    Named (w.sheet K f) (w.D K f) (Net.inquire Z w.ptr) := by
  intro u m
  obtain ⟨t,n,rfl⟩ := List.mem_map.mp m
  rw [Rack.uses]
  exact ⟨s.inside (b₀.transit n),s.pointer _ (b₀.transit n)⟩

omit b₀ s in
theorem panel_sub {A : Columns F} {d₀ : ℕ → I → F} {τ : ℕ → ℕ}
    (p : Net.Panel K V A d₀ η R X Z τ) (h₀ : Z'.Sublist Z) :
    Net.Panel K V A d₀ η R X Z' τ := by
  have h := h₀.subset
  exact ⟨⟨p.order.sublist h₀,fun _ m => p.later _ (h m),fun _ m => p.transit _ (h m),
    fun _ m => p.column _ (h m),fun _ m => p.row _ (h m),fun _ m => p.value _ (h m),
    fun _ m _ n => p.zero _ (h m) _ (h n),fun _ m => p.fresh _ (h m),
    fun _ m _ n => p.copy _ (h m) _ (h n)⟩,p.sub,p.init,fun _ m => p.pointer _ (h m),
    fun _ m => p.stop _ (h m),fun _ m => p.rear _ (h m)⟩

end NR15.Root.Booth
