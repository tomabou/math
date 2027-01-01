import WLMI.NumberHeight.Seeds

/-! # A single bound for unsuccessful trials in the search and for every returned coefficient -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false
variable {H M S w z₀ x₀ y₀ : ℕ}
open ProductBits (RecipeHeight RecipeCells Entries mapCost)
variable {hn : 0 < N} {v : Recipe K N} {c : ℕ}

open NumberHeight (Size Fits Stored Contains)
open _root_.WLMI.Flag (Alphabet letter)
variable {s : Alphabet K l}

theorem entries {v : Recipe K N} (h : Stored C.g N i recipe v) :
    RecipeHeight C.g v i := by
  apply h.all.sub
  rintro _ (⟨r,s,t,rfl⟩ | ⟨s,t,rfl⟩ | ⟨s,t,rfl⟩)
  · exact .inr (.inl ⟨r,s,t,rfl⟩)
  · exact .inr (.inr (.inl ⟨s,t,rfl⟩))
  · exact .inr (.inr (.inr ⟨s,t,rfl⟩))

theorem found (C : Machine K) (F : Factory) (t : ℕ) (hl : 0 < l) (s : Alphabet K l) :
    C.out (tree (F.generator (K:=K) t hl).program) ((Shape.letters C l).repr s) =
      recipeCode C (F.find t hl s) :=
  C.repr (p:=F.generator t hl) (smallPaired F.f t (F.Npos t) hl (F.bounds t) C.link) s

def Generated (F : Factory) (f : ℕ → ℕ) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] (C : Machine K), Laws C →
    ∀ {l t i} (hl : 0 < l) (s : Alphabet K l), t ≤ i → F.N t ≤ i → C.g.loss ≤ i →
      Letters C.g (letter s) i →
      C.safe (f i) (tree (F.generator (K:=K) t hl).program) ((Shape.letters C l).repr s) ∧
        RecipeHeight C.g (F.find t hl s) (f i)

theorem search (F : Factory) : ∃ f, ThreadBits.Poly f ∧ Generated F f := by
  obtain ⟨f,hf,run⟩ := F.certified.tame.executed
  refine ⟨_,NumberHeight.chain (init_poly F) (NumberHeight.cap_poly recipe hf) (init_in F),?_⟩
  intro K _ _ C L l t i hl s ht hn hg h
  have e := (seed_bound hl hn hg h t).mono (init_in F i)
  obtain ⟨a,b⟩ := run C L (F.Npos t) (fun _ => (0 : Fin 1)) (fun _ => 0)
    (getSeed t (F.N t) hl s) e (F.bounds t) (initial_settings C F ht)
  refine ⟨?_,entries (b.store e)⟩
  apply C.seq (C.free rfl)
  rw [initial_heads]
  exact C.mono a (Nat.le_add_right ..)

end WLMI.ThreadBits.Indexing
