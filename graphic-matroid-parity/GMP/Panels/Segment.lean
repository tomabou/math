import GMP.Panels.Accumulate

/-!
# Loop invariant for an executable prefix of the central query list
-/

namespace GMP.Panels.Stack.Arena

open GMP.Cost

variable {S X : Type} {n : ℕ} {D : Backend S} {G : Arena D X n}
  {program : Trial S} {x : X} {xs : Traces n}
  {u : Front (Fin n)} {w : Work S} {q : Buffer} {idx cap count : ℕ}

theorem Runs.segment (r : G.Runs program) (ready : G.Present x u w)
    (schedule : G.Scheduled q idx xs) (under : count < cap) (m : Mask)
    (cover : cap ≤ count + G.fuel x) :
    G.Finished x u w m cap count xs
      (Stack.segment program G.height cap count q (w,G.labels,m) xs.length idx) := by
  induction schedule generalizing x u w count m with
  | nil => exact empty ready under.le m q
  | @cons idx i j xs root entry _ ih =>
    have tested := r.test x u w ready (by omega) m _ _ root
    generalize run : program.run ((w,G.labels,m),G.height,i.val,j.val) = z at tested
    obtain ⟨⟨⟨w',l,m'⟩,flag⟩,cost⟩ := z
    unfold Tested at tested
    dsimp only at tested
    obtain ⟨y,v,next,rfl,event,paid⟩ := tested
    rw [List.length_cons]
    cases event with
    | no bad =>
      have signal := congrArg (fun z => z.1.2) run
      rw [segment_miss program cap count xs.length entry signal,run]
      have rest := ih next under m cover
      exact rest.miss r bad paid
    | @yes y p step bad =>
      have signal := congrArg (fun z => z.1.2) run
      by_cases full : count+1 = cap
      · rw [segment_full program xs.length entry signal full,run]
        exact stop next step full paid q
      · rw [segment_hit program xs.length entry signal full,run]
        have rest := ih next (count := count+1) (by omega) (applyPath G.labels m p)
          (by have := G.later _ _ _ step; omega)
        exact rest.hit r step bad paid

end GMP.Panels.Stack.Arena
