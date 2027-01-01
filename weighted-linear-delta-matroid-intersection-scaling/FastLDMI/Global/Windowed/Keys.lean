import FastLDMI.Global.Windowed.Branch

/-! # Every real directory identifier occurs only once per traversal -/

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


def keys (S : Script V W K) := S.map fun b => b.toNode.key

theorem marked (a : Outline v γ d u A S) (g : Live P A) {k : V × ℕ}
    (z : k ∈ keys S) : k.1 ∈ A.scope ∧ k.2 ≤ A.scope.card := by
  obtain ⟨b,t,rfl⟩ := List.mem_map.mp z
  have m := (a.locate t).2
  exact ⟨m.subset (m.live g).center,card_le_card m.subset⟩

theorem sibling_keys (p : s.Nodup)
    (r : ∀ i ∈ s, (keys (z i)).Nodup)
    (e : ∀ i ∈ s, ∀ k ∈ keys (z i), k.1 ∈ part C m i) :
    (keys (s.flatMap z)).Nodup := by
  induction s with
  | nil => simp [keys]
  | cons i s ih =>
    simp only [List.nodup_cons,List.forall_mem_cons] at p r e
    change (List.map _ (_ ++ _)).Nodup
    rw [List.map_append,List.nodup_append]
    refine ⟨r.1,ih p.2 r.2 e.2,?_⟩
    intro k a j b e
    subst j
    obtain ⟨c,g,y⟩ := List.mem_map.mp b
    obtain ⟨j,q,t⟩ := List.mem_flatMap.mp g
    have h := e.2 j q k (List.mem_map.mpr ⟨_,t,y⟩)
    exact p.1 (by rw [← (mem_part.mp (e.1 _ a)).2,(mem_part.mp h).2];exact q)

theorem outline_keys (a : Outline v γ d u A S) (g : Live P A) :
    (keys S).Nodup := by
  induction a with
  | point | pair => simp [keys]
  | @fork u C h q l φ x a p order s z w b f k ih =>
    have y : ∀ i ∈ order, i ∈ sons C x.m :=
      fun _ r => f.1.2 ▸ List.mem_toFinset.mpr r
    rw [keys,List.map_cons,List.nodup_cons]
    refine ⟨?_,sibling_keys (m:=x.m) (C:=C) f.1.1
      (fun _ r => ih _ (y _ r) (g.child (y _ r)).1)
      (fun _ r _ e => (marked (k _ (y _ r)) (g.child (y _ r)).1 e).1)⟩
    intro u
    obtain ⟨b,t,e⟩ := List.mem_map.mp u
    obtain ⟨j,p,m⟩ := List.mem_flatMap.mp t
    have t₁ := card_le_card ((k _ (y _ p)).locate m).2.subset
    have t₂ : b.scope.card = C.card := congrArg Prod.snd e
    exact (w.strict j).not_ge (t₂ ▸ t₁)

theorem unique (p : Whole v γ d C T S) (u : Forest P (inside C) T L) :
    (keys S).Nodup := by
  obtain ⟨l,s,t,k,rfl⟩ := p.layout
  have y : ∀ i ∈ l, i ∈ sons C T.m :=
    fun _ r => t.2 ▸ List.mem_toFinset.mpr r
  exact sibling_keys (m:=T.m) (C:=C) t.1
    (fun _ r => outline_keys (P:=P) (k _ (y _ r)) ⟨_,child_real u.stored (y _ r)⟩)
    (fun _ r _ b => (marked (P:=P) (k _ (y _ r)) ⟨_,child_real u.stored (y _ r)⟩ b).1)

end
end FastLDMI.Global.Windowed
