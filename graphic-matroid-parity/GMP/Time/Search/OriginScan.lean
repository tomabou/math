import GMP.Time.Search.ArriveTests

/-!
# Prefixes of the fixed input targets
-/

namespace GMP.Search.Origin

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

structure Listed (E : District.Config) (B : District.Book) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) (j : ℕ) : Prop where
  valid : ∀ ⦃W⦄, B.U W → ∃ i u c, i < j ∧ AtInput G s i u ∧ W = Quire.target E G s R i u c
  done : ∀ ⦃i u⦄, i < j → AtInput G s i u → ∃ c, B.U (Quire.target E G s R i u c)

namespace Listed

theorem zero (a : ∀ W, ¬ B.U W) : Listed E B G s R 0 :=
  ⟨fun W h => (a W h).elim,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩

variable (d : Listed E B G s R j)
include d

theorem release (p : Quire.Board E G s R) (e : AtInput G s j u) :
    Calendar.ReleaseAt E B V (Quire.target E G s R j u B.clock) true := by
  refine ⟨⟨target_fits p e _,rfl,p.legal (Geometry.Base.original G s u) _ _ _ _,?_,
    fun h => (h rfl).elim⟩,⟨fun h => (h rfl).elim,?_⟩,by simp⟩
  · intro v h eq
    obtain ⟨i,_,_,lt,_,rfl⟩ := d.valid h
    have p := pin_id eq
    change i+1 = j+1 at p
    omega
  intro _ _ _ _ _ nz
  exact (nz rfl).elim

theorem advance (e : AtInput G s j u) (m : B'.U = City.post B.U (Quire.target E G s R j u B.clock)) :
    Listed E B' G s R (j+1) := by
  constructor
  · intro W h
    rw [m] at h
    rcases h with h|rfl
    · obtain ⟨i,v,c,lt,f,rfl⟩ := d.valid h
      exact ⟨i,v,c,by omega,f,rfl⟩
    exact ⟨j,u,_,by omega,e,rfl⟩
  intro i v lt f
  rw [m]
  by_cases b : i = j
  · subst i
    have a := Option.some.inj (Eq.trans (Eq.symm f) e)
    subst v
    exact ⟨_,Or.inr rfl⟩
  obtain ⟨c,h⟩ := d.done (by omega) f
  exact ⟨_,Or.inl h⟩

end Listed

end GMP.Search.Origin

/-!
# Installation in the original input order
-/

namespace GMP.Search.Origin

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

def step (lib : GMP.Search.Desk.Library X) (z : ℕ × ℕ × Bindery.Desk X) :=
  Cost.frame (Bindery.insert lib true Bindery.original) (z.2.1,z.1,z.2.2)

def pass (lib : GMP.Search.Desk.Library X) (z : ℕ × Bindery.Desk X) :=
  Cost.loop z.1 (fun i s => step lib (i,s)) z

def targets (lib : GMP.Search.Desk.Library X) (z : Bindery.Desk X) :=
  Cost.bind (Cost.size z.2.1.input) fun n =>
  Cost.bind (pass lib (n,z)) fun t => ret t.2

theorem step_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (step lib) := by
  certify_cost [Bindery.insert_checked lib true (original_expr (X:=X))]

theorem pass_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (pass lib) := by
  certify_cost [step_checked lib]

theorem targets_checked (lib : GMP.Search.Desk.Library X) : Checked Bit (targets lib) := by
  certify_cost [pass_checked lib]

attribute [local irreducible] Bindery.insert

theorem one (p : Quire.Board E G s q.data.rows) (r : q.Ready G s t f)
    (w : Calendar.OK lib E B V) (h : Listed E B G s q.data.rows j) (e : AtInput G s j u) :
    ∃ B' V' c, step lib (j,2*m,desk E B V q) = ((2*m,desk E B' V' q),c) ∧
      Listed E B' G s q.data.rows (j+1) ∧ Flow lib E B B' V V' true 1 c (tariff lib E) := by
  obtain ⟨i,m,b⟩ := original_eq r e E B V
  obtain ⟨B',V',l,a,d⟩ := Coffer.spec w (h.release p e)
  have y := insert_eq m a
  refine ⟨B',V',i+l+2,?_,h.advance e d.present,
    (Flow.one d).grow le_rfl (by unfold tariff; omega)⟩
  simp only [step,Cost.frame,y]

end GMP.Search.Origin

/-!
# One count per input location, including both ends of a label
-/

namespace GMP.Search.Origin

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

attribute [local irreducible] step

theorem through (p : Quire.Board E G s q.data.rows) (r : q.Ready G s t f)
    (w : Calendar.OK lib E B V) (h : ∀ W, ¬B.U W) (b : j ≤ 2*m) :
    ∃ B' V' c, Cost.loop j (fun i s => step lib (i,s)) (2*m,desk E B V q) =
      ((2*m,desk E B' V' q),c) ∧
      Listed E B' G s q.data.rows j ∧ Flow lib E B B' V V' true j c (1+j*Bindery.rate lib E) := by
  induction j with
  | zero =>
    exact ⟨B,V,1,rfl,Listed.zero h,(Flow.zero w true).grow le_rfl (by simp)⟩
  | succ j ih =>
    obtain ⟨A,Y,i,g,hs,u⟩ := ih (by omega)
    have r' : j < (config G.matrix s).input.length := by rw [show (config G.matrix s).input.length = 2*m from Reverse.input_size]; omega
    obtain ⟨D,Z,l,v,a,s⟩ := one p r u.ok hs (List.getElem?_eq_getElem r')
    refine ⟨D,Z,i+l+2,?_,a,(u.plus s).grow le_rfl ?_⟩
    · rw [Cost.loop_succ,g]
      simp only [v]
    rw [Nat.succ_mul,Bindery.rate]
    omega

theorem targets_eq (p : Quire.Board E G s q.data.rows) (r : q.Ready G s t f)
    (w : Calendar.OK lib E B V) (h : ∀ W, ¬B.U W) :
    ∃ B' V' c, targets lib (desk E B V q) = (desk E B' V' q,c) ∧
      Listed E B' G s q.data.rows (2*m) ∧
      Flow lib E B B' V V' true (2*m) c (4+2*m*Bindery.rate lib E) := by
  have size : q.input.size = 2*m := by
    rw [← Array.length_toList,r.list,List.length_map]; exact Reverse.input_size
  obtain ⟨D,Z,c,e,k,d⟩ := through p r w h le_rfl
  have eq : Cost.size (desk E B V q).2.1.input = (2*m,1) := Prod.ext size rfl
  refine ⟨D,Z,1+(c+0+1)+1,?_,k,d.grow le_rfl (by omega)⟩
  simp only [targets,Cost.bind,eq,pass,e,ret]

end GMP.Search.Origin

