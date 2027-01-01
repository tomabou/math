import FastLDMI.Global.Windowed.Around

/-! # Sequential composition at disjoint child subtrees -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}


structure Related (c₀ : Settings V W) (ω : Axis W) (solver : Solver K) (P : Input V K)
    (keep : Mask V) (A : Node V K) (S : Script V W K) : Prop where
  erase : ∀ R₀ F₀, Full c₀ R₀ F₀ A →
    ∃ F₁, Sweep false c₀ ω solver P keep S R₀ F₀ R₀ F₁ ∧ Partial c₀ keep R₀ F₁ A ∧
      Apart c₀.d A.scope R₀ R₀ F₀ F₁
  insert : ∀ R₀ F₀, Partial c₀ keep R₀ F₀ A →
    ∃ R₁ F₁, Sweep true c₀ ω solver P keep S R₁ F₁ R₀ F₀ ∧ Full c₀ R₁ F₁ A ∧
      Apart c₀.d A.scope R₀ R₁ F₀ F₁

variable (g₀ : Stock c₀.γ c₀.d) (uniq : s.Nodup)
    (m₀ : ∀ i ∈ s, Live P (top C T i))
    (p₀ : ∀ i ∈ s, Related c₀ ω solver P keep (top C T i) (z i))
include g₀ uniq m₀ p₀

theorem down (y : ∀ i ∈ s, Full c₀ R₀ F₀ (top C T i)) :
    ∃ F₁, Sweep false c₀ ω solver P keep (s.flatMap z) R₀ F₀ R₀ F₁ ∧
      (∀ i ∈ s, Partial c₀ keep R₀ F₁ (top C T i)) ∧ Around c₀.d C T.m s R₀ R₀ F₀ F₁ := by
  induction s generalizing F₀ with
  | nil => exact ⟨_,.nil ..,(by simp),Around.nil ..⟩
  | cons i s ih =>
    simp only [List.nodup_cons,List.forall_mem_cons] at *
    obtain ⟨F,t,r,a⟩ := p₀.1.erase _ _ y.1
    obtain ⟨F',t',r',a'⟩ := ih uniq.2 m₀.2 p₀.2
      (fun j k => (y.2 j k).reframe (a.off (distinct (fun e => uniq.1 (e.symm ▸ k)))) g₀ (m₀.2 j k))
    exact ⟨F',t.append t',⟨r.reframe g₀ m₀.1 (a'.fresh uniq.1),r'⟩,.insert a a'⟩

theorem up (y : ∀ i ∈ s, Partial c₀ keep R₀ F₀ (top C T i)) :
    ∃ R₁ F₁, Sweep true c₀ ω solver P keep (s.flatMap z) R₁ F₁ R₀ F₀ ∧
      (∀ i ∈ s, Full c₀ R₁ F₁ (top C T i)) ∧ Around c₀.d C T.m s R₀ R₁ F₀ F₁ := by
  induction s generalizing R₀ F₀ with
  | nil => exact ⟨_,_,.nil ..,(by simp),Around.nil ..⟩
  | cons i s ih =>
    simp only [List.nodup_cons,List.forall_mem_cons] at *
    obtain ⟨R,F,t,r,a⟩ := ih uniq.2 m₀.2 p₀.2 y.2
    obtain ⟨R',F',t',r',a'⟩ := p₀.1.insert _ _ (y.1.reframe g₀ m₀.1 (a.fresh uniq.1))
    exact ⟨R',F',t'.append t,⟨r',fun j k =>
      (r j k).reframe (a'.off (distinct (fun e => uniq.1 (e.symm ▸ k)))) g₀ (m₀.2 _ k)⟩,.finish a a'⟩

end
end FastLDMI.Global.Windowed
