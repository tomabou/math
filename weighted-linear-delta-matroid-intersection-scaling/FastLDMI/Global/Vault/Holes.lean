import FastLDMI.Global.Vault.Loose

/-! # Isolation and exact recovery of a branch's storage pool -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Vault
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}


variable (s₀ : Stock γ d) (v₀ : Reserved d C m j pool) (f₀ : Spoke.Top C m j)
    (z₀ : Unchanged C d.real pool F₀ F₁)

include s₀ v₀ z₀ in
theorem off (t : ¬ area d C r₀) : F₁ r₀ = F₀ r₀ := by
  apply z₀
  · rintro e
    obtain ⟨i,y,rfl⟩ := mem_image.mp e
    exact t ((Depot.real s₀).mpr y)
  exact fun u => t (aux_area ((v₀.2 _).mp u))

include s₀ z₀ in
theorem preserved (g : 0 < d.tier r₀) (z : r₀ ∉ pool) : F₁ r₀ = F₀ r₀ := by
  refine z₀ _ ?_ z
  intro u
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  exact g.ne' (s₀.live i)

include s₀ v₀ f₀ z₀ in
theorem children_safe (p : i ∈ sons C m) : Shield d (part C m i) F₀ F₁ :=
  fun _ t g => preserved s₀ z₀ g (fun w => separate f₀ p ((v₀.2 _).mp w) t)

include v₀ f₀ in
theorem blank (y : Holes d C m [] F₀) : Clay.Clear pool F₀ := by
  intro i t
  have q := (v₀.2 _).mp t
  exact y _ (aux_area q) (by rw [q.2.1];exact Nat.succ_pos _) (by simp)
    (fun _ z => separate f₀ z q)

include s₀ z₀ in
theorem secured (y : Holes d C m [] F₀) : Holes d C m pool F₁ :=
  fun i t h z v => (preserved s₀ z₀ h z).trans (y i t h (by simp) v)

include s₀ z₀ in
theorem recovered (y : Holes d C m pool F₀) (c : Clay.Clear pool F₁) : Holes d C m [] F₁ := by
  intro i t h _ v
  by_cases z : i ∈ pool
  · exact c _ z
  exact (preserved s₀ z₀ h z).trans (y _ t h z v)

theorem outward {t₀ : Option (Item V W K)} (u : h ∈ C)
    (v : ∀ w, ¬area d C w → F₁ w = F₀ w) :
    Apart d C R₀ (Slate.change R₀ h C.card t₀) F₀ F₁ :=
  ⟨fun i n b => Slate.other _ _ (b.imp (fun t e => t (e.symm ▸ u)) (fun e => e.ne')),v⟩

end
end FastLDMI.Global.Vault
