import GMP.Common.Prefix

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix
open GMP.Trail GMP.Search.Names

variable {v w p q : Node n m} {L : Library}
  {l u₁ u₂ : List (Node n m × Node n m)} {r : ℕ → Node n m}

theorem aligned (run : Change.Lineage G.matrix s t h.code) (gate : h.Passage r)
    (hi : h.family.keep k i) (walk : Walk h.code v l)
    (first : (h.code x).1 = some v) (here : h.exposedHere i x) :
    ∃ a b, l = a ++ b ∧ h.Stays i x a ∧ h.Gone i b ∧
      h.BoundaryName r i x (Trail.front (ids b)) := by
  have forest := h.codeForest run
  induction walk generalizing x with
  | @last v z code =>
    obtain rfl := forest.unique first (congrArg Prod.fst code)
    exact ⟨_,[],(List.append_nil _).symm,fun u m => by
      obtain rfl := List.mem_singleton.mp m
      exact ⟨here,rfl⟩,by simp [Gone],.inl rfl⟩
  | @step v j z code l next ih =>
    have left : (h.code z).1 = some v := congrArg Prod.fst code
    have right : (h.code z).2 = some j := congrArg Prod.snd code
    obtain rfl := forest.unique first left
    obtain ⟨y,ys,rfl,head⟩ := next.cons
    by_cases my : y ∈ h.members i
    · obtain ⟨inside,lv⟩ := h.continues_inside run hi here right head my
      obtain ⟨a,b,eq,stay,gone,bound⟩ := ih head inside
      refine ⟨(v,x)::a,b,by rw [List.cons_append,← eq],stay.cons here lv,gone,?_⟩
      simpa only [BoundaryName,lv] using bound
    obtain ⟨eq,price⟩ := (gate _ hi _ here _ right _ head).resolve_left (fun z => my z.1.1)
    exact ⟨[(v,x)],_,rfl,fun u m => by
      obtain rfl := List.mem_singleton.mp m
      exact ⟨here,rfl⟩,h.gone_after run hi next my,
      .inr ⟨congrArg num eq.symm,price⟩⟩

end GMP.Panels.FrozenChart
