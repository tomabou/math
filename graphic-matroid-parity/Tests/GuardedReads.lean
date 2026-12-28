import GMP.Strict.Solver

/-!
# What the guarded visit supplies to the forest test

The event list alone records no addresses. This calculation isolates
the actual call made on a visit. It returns precisely the four input
endpoints in their original order, including repeated endpoints.
The rest of the offer starts on that pair immediately after its binding.
-/

namespace GMP.Execution.Strict.Checks

open GMP.Reduction.ArrayCode

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem entry (j : Fin m) :
    reader.protect.Safe ((GMP.encode G).2,j.val) = Physical.only (raw G j,block) := by
  rw [direct _ direct_reader]
  apply congrArg Physical.only
  apply Prod.ext
  · have rawRead := (Screen.labels_run (GMP.encode G).2 j.val).trans (readPair_eq G j)
    have payload := congrArg Prod.fst rawRead
    exact (reader.protect_spec _).2.1.trans ((reader_eq _).1.trans payload)
  have inRange : 4*j.val+3 < (GMP.encode G).2.size := by
    rw [(Endpoints.encode_valid G).1]
    omega
  exact reader_events _ _ inRange

def withOffer (events : List Event) : List Event :=
  .arithmetic :: .assign :: .arithmetic :: .assign :: (block ++ .assign :: events)

/-- The remaining offer receives label m-(i+1) and the endpoints
produced by the four guarded accesses in this very execution. -/
theorem handoff (r : Rest) {i : ℕ} {x : Screen.State} {z : Log Screen.State}
    (hi : i < m) (same : x.1 = (GMP.encode G,m))
    (run : (dispatch reader r).explicit.Safe (i,x) z) :
    let j : Fin m := ⟨m-(i+1),by omega⟩
    ∃ y : Log Screen.State, r.explicit.Safe ((j.val,x),raw G j) y ∧
      z = (y.1,withOffer y.2) := by
  let j : Fin m := ⟨m-(i+1),by omega⟩
  rw [dispatch,Code.explicit,Code.Safe,Physical.join] at run
  obtain ⟨u,hu,v,hv,rfl⟩ := run
  change (i+1,[Event.arithmetic]) = u at hu
  subst u
  rw [Code.explicit,Code.Safe,Physical.join] at hv
  obtain ⟨s,hs,t,ht,rfl⟩ := hv
  change (x.1.2-(i+1),[Event.arithmetic]) = s at hs
  rw [same] at hs
  subst s
  change (Code.bind (ScalarTerm.input request reader) r).explicit.Safe (j.val,x) t at ht
  rw [Code.explicit,Code.Safe,ScalarTerm.protect,ScalarTerm.Safe] at ht
  have route : request.run (j.val,x) = ((GMP.encode G).2,j.val) := by
    change (x.1.1.2,j.val) = _
    rw [same]
  rw [route,entry,Physical.join] at ht
  obtain ⟨w,hw,y,hy,rfl⟩ := ht
  change (raw G j,block) = w at hw
  subst w
  exact ⟨y,hy,rfl⟩

end GMP.Execution.Strict.Checks

