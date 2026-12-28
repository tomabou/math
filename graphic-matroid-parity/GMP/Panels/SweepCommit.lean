import GMP.Panels.SweepAdvance

/-!
# The concrete backend meets the success clause of the stack sweep
-/

namespace GMP.Panels.Commit.Controller

open GMP.Cost Colors Dispatch Stack

variable {S X R : Type} {n : ℕ} {D : Service S} {G : Controller D X R n}
  {x : X} {j : Log} {b : Book} {a : Buffer} {s : Desk S}
  {u : Front (Fin n)} {U : Finset ℕ} {t : Timing}

theorem System.path (A : System G) (ready : Ready G x U u a j t b s)
    (free : 0 < G.fuel x)
    (p : (G.virtual x).Path G.height)
    (root : G.central (p.pair G.height).1 (p.pair G.height).2)
    (held : Stored a (p.trace (G.height+1))) :
    G.arena.Advanced (x,U) u (work a j t b s) (p.pair G.height).1 (p.pair G.height).2 := by
  let P := A.phase x ready.good
  obtain ⟨groups,loc⟩ := P.plateau j b ready.layout
  have reads := P.reads j b ready.layout u ready.tied ready.accurate p root
  obtain ⟨a',z,_,_,e₀,corr,read,run⟩ :=
    execute_spec reads P.copies.toRestriction P.bases ready.fit held ready.accurate
      P.level loc ready.timing j G.owner G.movePrice
  obtain ⟨y,⟨next⟩⟩ := A.shift x ready.good j b ready.layout free p root z corr (paired_resolve e₀ read)
  let Q := A.phase y next.good
  obtain ⟨m⟩ := exists_footprints P.copies corr.after.path ready.accurate
  have move := fun U' t' v c now eff =>
    (next.transition U t U' t' ready.timing now u ready.tied ready.accurate m v c eff).2.2
  obtain ⟨U',t',v,c,s',paid,e,now,fit,_,eff,pay⟩ :=
    run corr.after.path P.copies m (G.dates y) (G.catalog y) next.survey next.registered
      next.schedule (next.level Q) next.stable move
  obtain ⟨logged,tied,accurate⟩ :=
    next.after Q ready.timing now ready.tied ready.accurate eff
  have safe := eff.save groups next.fresh corr (funds (G.catalog x) u G.entryPrice) G.movePrice
  have current : Ready G y U' v a' (j.after b (G.chosen z)) t' c s' :=
    ⟨next.good,logged,now,tied,fit,accurate,
      (Array.getElem?_eq_some_iff.mp (read _ le_rfl)).choose⟩
  have actual : (backend G.entry D).commit.run (work a j t b s,G.arena.height) =
      (work a' (j.after b (G.chosen z)) t' c s',paid) := commit_eq G.entry D e
  unfold Arena.Advanced
  rw [actual]
  refine ⟨(y,U'),v,G.submitted z,present.mpr current,next.succeeds,trace_length _ _,
    stored_iff.mpr read,next.missed,?_⟩
  change paid + G.arena.account (y,U') v (work a' (j.after b (G.chosen z)) t' c s') ≤
    G.arena.account (x,U) u (work a j t b s) + G.fee
  rw [account,account,fee]
  simp only [funds,chosen] at safe pay ⊢
  omega

theorem System.commit (A : System G) (r : State X) (u : Front (Fin n)) (w : Work (Aux × S))
    (ready : G.arena.Present r u w) (free : 0 < G.arena.fuel r) (i k : Fin n) (root : G.arena.central i k)
    (xs : Traces n) (route : (G.arena.board r).Route i k xs)
    (record : Stored w.2 ((i,k)::xs)) : G.arena.Advanced r u w i k := by
  obtain ⟨x,U⟩ := r
  obtain ⟨⟨⟨⟨⟨j,t⟩,b⟩,s⟩,r⟩,a⟩ := w
  have h : Ready G x U u a j t b (s,r) := present.mp ready
  have size : xs.length = G.height := route.length.1.symm.trans (A.roots x h.good i k root).1
  have atDepth : ∃ p : (G.virtual x).Path G.height, p.pair G.height = (i,k) ∧
      p.trace G.height = xs := by rw [← size]; exact route.path
  obtain ⟨p,top,trace⟩ := atDepth
  have storedPath : Stored a (p.trace (G.height+1)) := by
    rw [Board.Path.trace_succ,top,trace]
    exact record
  have hit : G.central (p.pair G.height).1 (p.pair G.height).2 := by rw [top]; exact root
  have result := A.path h free p hit storedPath
  rw [top] at result
  exact result

end GMP.Panels.Commit.Controller
