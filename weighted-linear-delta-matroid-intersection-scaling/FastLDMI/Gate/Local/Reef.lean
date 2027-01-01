import FastLDMI.Gate.Local.Column

/-! # Compiling arbitrary terminal lists and replaying stored labels

The terminal list has no bound and the initial free set is arbitrary.
Replay uses only the order of the stored graph.
-/
open Matrix Finset LDMI
namespace FastLDMI.Gate.Local
open Arms Dag TJ Wave Audit.Calls
noncomputable section

variable {I K E : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {C : Board I K} {A L J : Finset I} {p k : I} {s : State I}
    {l : List E} {d : E → Column I K} {o : Order I}
    {φ ψ : I → I} {T : List (I × I)} {S : List (Script I K)} {n : ℕ}

/-- Replay the same probes, including the actual paid hand for each pair. -/
theorem replay_series (e : ExecSeries o (symbols C) A L φ T J ψ S n) (U : Finset I) :
    ∃ v m, Cull.Pay.Walk o C A L φ U T S v m := by
  induction e generalizing U with
  | nil => exact ⟨_,_,.stop⟩
  | @cons L φ i j R ξ P T J ψ S a b e _ ih =>
    obtain ⟨v,m,r⟩ := ih (Cull.Pay.hand o C A L φ R ξ U (i,j) P).result.free
    exact ⟨_,_,.more e r⟩

theorem finish (o : Order I) (h : On C A k 0 s.left s.rep) (T : List (I × I)) :
    ∃ D n, Reef.Finish o C A s T D n := by
  obtain ⟨_,_,_,b⟩ := Series.terminates h.paint h.fade T
  obtain ⟨n,e⟩ := b.run o
  obtain ⟨v,m,d⟩ := replay_series e s.free
  exact ⟨_,_,.stop h.paint.sub e d⟩

theorem walk (o : Order I) (b : Dock C A p k) (U : Finset I)
    (j : ∀ e ∈ l, New A k (d e) (lit (d e))) (f : E → Bool) :
    ∃ w z n, Reef.Walk o C A p k d f (Reef.init k U) l w z n ∧
      On C A k 0 z.left z.rep := by
  have a := Wave.Valid.first b (show U.erase k ⊆ univ.erase k from
    erase_subset_erase k (subset_univ U))
  cases l with
  | nil => exact ⟨_,_,_,.nil,a.zero⟩
  | cons e l =>
    obtain ⟨_,u,_,_,g,h,_⟩ := Wave.execute b a (j e (.head _)) (f e) o
    obtain ⟨r,m,q⟩ := restore_column (s:=Reef.init k U) g
    obtain ⟨w,z,n,_,v,_,t,_⟩ := Reef.execute o b h.valid
      (l:=l) (d:=d) (fun x y => j x (.tail _ y)) f
    exact ⟨_,_,_,.cons q v,t.valid.2.zero⟩

theorem reef_compile (o : Order I) (b : Dock C A p k) (U : Finset I)
    (j : ∀ e ∈ l, New A k (d e) (lit (d e))) (f : E → Bool) (T : List (I × I)) :
    Linked (Reef.engine o) (C,A,p,k,U,d,f,l,T) 0 pass
      (Reef.compile o (C,A,p,k,U,d,f,l,T)) := by
  obtain ⟨w,z,n,x,h⟩ := walk o b U j f
  obtain ⟨D,m,y⟩ := finish o h T
  refine Linked.direct (p:=Reef.engine o) (x:=(C,A,p,k,U,d,f,l,T))
    (Reef.engine_det o) ([],⟨[],[]⟩)
    ⟨(w,D),(Reef.beginAt o k U).time+n+m+Reef.overhead,z,n,m,?_,y,rfl⟩
  rw [(Reef.begin_spec o k U).1]
  exact x

theorem reef_recover (o : Order I) (a : Reef.Cell E I K)
    (h : Ordered (view (symbols a.graph) 0)) :
    Linked (Reef.find o) a 0 pass (Reef.recover o a) := by
  obtain ⟨q,n,e⟩ := recover_terminates h o a.label
  exact Linked.direct (p:=Reef.find o) (x:=a) (Reef.det o) ∅ ⟨q,n,e⟩

end
end FastLDMI.Gate.Local
