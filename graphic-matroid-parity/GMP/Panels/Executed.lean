import GMP.Panels.Settle

/-!
# Correctness and charge of an actual commitment

The hypotheses after the upward pass concern only the realized
trajectory. No numerical calls are made between the class tests
and the physical erasures except for deleting current rows.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry

variable {R S : Type} {n h i price cap : ℕ} {q : Directory S}
  {b c : Book} {a : Buffer} {j : Log} {t t' : Timing} {order : Order n} {o : Owners n}
  {C C' : Catalog q n} {u v w : Front (Fin n)} {s : Desk S}
  {E : Staged S} {N : Names n R} {V : Board (Fin n)} {B : Board R}
  {g : Board.Copies V B N.unit} {p : B.Path h} {z : Positions (Fin n)}
  {F : Cuts.Forest} {G : Cuts.Scheme F} {f : Cuts.Map n}
  {D D' : Cuts.Dates} {U U' : Finset ℕ}

theorem execute_eq (x : Machine S) (E : Staged S) (q : Directory S) :
    execute E q x = Cost.bind (resolveStack E x) fun y =>
      Cost.bind (settle q y) (advanceStack q) := by
  simp only [execute,settle,Cost.bind,Prod.mk.injEq,true_and]
  omega

def workload (F : Funds S) (b : Book) (p z : Positions (Fin n)) (h cap : ℕ) :=
  cost F b p h 0 + overheads b z h + cap + 37*h + 3

theorem execute_spec {path : V.Path h}
    (reads : ReadsPath E (funds C u price) N B h b order path.pair)
    (k : Board.Restriction V B N.unit)
    (origins : ∀ x, V.level x = 0 → V.source x = true → N.actual x = N.unit x)
    (fit : Fits C u s) (record : Stack.Stored a (path.trace (h+1)))
    (acc : V.Accurate u) (lev : C.level = V.level) (loc : Located C b)
    (ok : Timing.Present G f D U t) (j : Log)
    (o : Owners n) (cap : ℕ) :
    ∃ a' z s₀ k₀, resolveStack E (inputs h a j t b s) = (inputs h a' j t b s₀,k₀) ∧
      Corridor N B h b order path.pair h z ∧ Holds a' z h ∧
      ∀ (p : B.Path h) (g : Board.Copies V B N.unit) (m : Board.Footprints g p u)
        (D' : Cuts.Dates) (C' : Catalog q n),
        CanSurvey g p b order z →
        Admitted b order j.2.1 o j.1.2 (sequenceOf z h) →
        Cuts.ScheduleOK G (j.after b (sequenceOf z h)).tally b D (sequenceOf z h) D' →
        C'.level = C.level → C'.price = C.price →
        let xs := sequenceOf z h
        (∀ U' t' v c, Timing.Present G f D' U' t' →
          Changes m b c (barred o order f j b xs t t') v →
          Nonempty (Moves C C' v c z h cap)) →
        ∃ U' t' v c s' paid,
          execute E q (inputs h a j t b s) = (inputs h a' (j.after b xs) t' c s',paid) ∧
          Timing.Present G f D' U' t' ∧ Fits C' v s' ∧ (j.log b xs).size = j.1.2.size ∧
          Changes m b c (barred o order f j b xs t t') v ∧
          paid + bills o (j.after b xs) G D' U' + fund C' v s' ≤
            bills o j G D U + fund C u s +
              workload (funds C u price) b path.pair z h cap := by
  obtain ⟨a',z,s₀,k₀,e₀,corr,read,fit₀,pay₀⟩ :=
    resolveStack_spec reads k origins fit record j t
  refine ⟨a',z,s₀,k₀,e₀,corr,read,?_⟩
  intro p g m D' C' survey all plan eq same xs move
  obtain ⟨U',t',v,c,s₁,k₁,e₁,ready,fit₁,sz,eff,pay₁⟩ :=
    settle_spec m acc fit₀ lev survey read loc all ok plan
  obtain ⟨moves⟩ := move U' t' v c ready eff
  obtain ⟨s',k₂,e₂,done,pay₂⟩ :=
    advanceStack_spec moves read fit₁ eq same (j.after b xs) t'
  refine ⟨U',t',v,c,s',k₀+(k₁+k₂+1)+1,?_,ready,done,sz,eff,?_⟩
  · unfold xs at e₂ ⊢
    simp only [execute_eq,Cost.bind,e₀,e₁,e₂]
  · unfold xs workload
    omega

end GMP.Panels.Commit
