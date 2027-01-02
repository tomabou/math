import NR15.Root.Honest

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

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable (c₀ : Fabric X D x w v L B line (tonesAt χ price))
    (v₁ : Inputs (input B) (x.named ∪ D) v e₀ χ)
    (t₀ : Holding K owner f G₀ e₀ (Sheet.sequence x w v η L) q₀ H₀)
    (z₀' : Stack.Lists g₁ (G₀.image e₀))

local notation "tokens" => Sheet.sequence x w v η L
local notation "pass" => remaining g₁ H₀
local notation "awards" => medals B g₁ H₀ E₀

include c₀ v₁

theorem Fabric.tint (n : i ∈ x.named) (h : v i k₀ ≠ 0) :
    (names B i).2.1 = χ k₀ := by
  have a := mem_union_left D n
  have t := c₀.ready.paint.single _ a k₀ h
  have q := ((c₀.ribbon false).bound _ (mem_union_left D (c₀.ready.grows.ext.sub n))).2
  rw [tones,inherit_old (c₀.ready.issued.old a)] at q
  exact congrArg Prod.fst (q.trans t.symm)

include t₀ z₀'

theorem Fabric.side (p : Within e₀ G₀ H₀ u χ mem g)
    (m : j < (tokens).length) (n : j ∉ selected G₀ e₀ H₀)
    (t : Lit u (Wires.palette (publish B) j)) :
    evaluate (code B u pass) mem ((Wires.complete (publish B)).2 j) =
      g ⬝ᵥ (tokens)[j].1 := by
  obtain ⟨g',h,e⟩ := p.pad
  rw [← e _ (fun _ m₀ => t₀.vanish m n m₀)]
  have r : j < L.length := by simpa [Sheet.sequence] using m
  have l := (remaining_spec z₀' H₀ j).mpr n
  have d := listed_publish B (show j < Loom.size B from by rwa [c₀.size])
  have t' : Lit u (cell B j).2.1 := by rw [← d]; exact t
  have y := c₀.hold (v₁ u g' mem h) r t' l
  rw [← d] at y
  simpa only [Sheet.sequence,List.getElem_map] using! y

theorem Fabric.pointer (p : Within e₀ G₀ H₀ u χ mem g)
    (m : k₀ ∈ G₀) (n : (H₀ (e₀ k₀)).1 = false) (d : (H₀ (e₀ k₀)).2.2.2 ≠ 0)
    (j : i ∈ x.named) (q : q₀ k₀ = v i) (b : ∀ k ∈ G₀, q₀ k₀ k = 0)
    (l : Lit u (χ k₀)) :
    evaluate (code B u pass) mem (names B i).1 = g ⬝ᵥ q₀ k₀ := by
  obtain ⟨g',h,e⟩ := p.pad
  rw [← e _ (fun k w _ => b k w)]
  obtain ⟨_,_,r⟩ := t₀ _ m
  have z := r.correction (by simp [n])
  obtain ⟨k,s⟩ : ∃ k, q₀ k₀ k ≠ 0 := by
    by_contra! v
    exact (z.present d).visible (by simp only [show q₀ k₀ = 0 from funext v]; exact zero_mem _)
  have a := (r.tint (Z₀:=medals B g₁ H₀ (fun _ => Stack.zero)) (c₀.published v₁ η) (by simp [n]) d).1 k s
  rw [q] at s ⊢
  have t : Lit u (names B i).2.1 := by rw [c₀.tint v₁ j s,a]; exact l
  exact c₀.old (v₁ u g' mem h) (mem_union_left _ j) t pass


theorem Fabric.exclusives
    (e : ∀ k ∈ G₀, ∃ i ∈ x.named, q₀ k = v i ∧ (H₀ (e₀ k)).2.2.1 = (names B i).1)
    (t : ∀ k ∈ G₀, ∀ j ∈ G₀, q₀ k j = 0) :
    Wires.Small e₀ χ G₀ (base B) tokens awards q₀ := by
  obtain ⟨a,b⟩ := medals_lists z₀' H₀ B E₀
  refine ⟨a,b,?_,?_,c₀.guard false _,c₀.guard true _,?_,?_⟩
  · intro mem g p i m d
    exact c₀.side v₁ t₀ z₀' (u:=false) (fun j z _ => p j z) m
      (mem_sdiff.mp d).2 (lit_true _)
  · intro mem g p i m d
    exact c₀.side v₁ t₀ z₀' (u:=true) (fun j z t => p j ⟨z,t rfl⟩) m
      (mem_sdiff.mp d.1).2 (fun _ => d.2)
  · intro k m n d mem g p
    obtain ⟨i,w,r,y⟩ := e k m
    change evaluate (code B false pass) mem (H₀ (e₀ k)).2.2.1 = _
    rw [y]
    exact c₀.pointer v₁ t₀ z₀' (u:=false) (fun j z _ => p j z)
      m n d w r (t _ m) (lit_true _)
  intro k m n d l mem g p
  obtain ⟨i,w,r,y⟩ := e k m
  change evaluate (code B true pass) mem (H₀ (e₀ k)).2.2.1 = _
  rw [y]
  exact c₀.pointer v₁ t₀ z₀' (u:=true) (fun j z t => p j ⟨z,t rfl⟩)
    m n d w r (t _ m) (fun _ => l)

end NR15.Root.Loom
