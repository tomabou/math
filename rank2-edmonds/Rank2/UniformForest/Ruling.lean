import Rank2.UniformForest.Inquest

/-! Join recovered columns to the pending challenges and emit
one status and (if needed) one seal at each root. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Screening

variable {B E : Support m} {A : Wire} {c : ℕ}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {a : Bank A (Line m) Unit} {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {x : Activation.Spots m p} {s : Pointers E p} {d : Road m}
    {G : Tree B} {z : Fin m}

variable {Y : Memory m p} {J : Journal Y} {P : Draft J} {H : Draft.Shape J}
    {D : Sheet m} {l : Bits m} {F : Scan.Frames m} {i : P.Nodes}

variable {y : Directory m} {U : Support m} {t : Bundle P}
open scoped Classical


def close : Tag m p → Option (Fin p) → Option (Receipt m p)
  | .single i d, _ => some (.self i d d)
  | .pair i j d, some a => some (.two i j a d)
  | _, _ => none

theorem closed (v : Valid B p) (a : Option (Fin p)) :
    OrBlank ((view v).close a) (close v.val a) := by
  rcases v with ⟨v,h⟩
  cases v <;> cases a <;> first
    | rfl
    | exact ⟨_,rfl,rfl⟩

def emit (v : Vector (Tag m p) m) (a : Vector (Option (Fin p)) m) :
    Run (Reports m p) :=
  fill (fun i => .step (close (v.get i) (a.get i)) 20)

theorem emitted (v : Bundle P) (a : Answers P) :
    Post (emit v.data a.data) (fillW m 20) 0 (Filed (Draft.judged (translate v) (read a))) := by
  refine (fill_ok (f:=fun i => Run.step (close (v.data.get i) (a.data.get i)) 20)
    (w:=20) (b:=0) (P:=fun i r => r = close (v.data.get i) (a.data.get i))
    (fun i => ⟨rfl,le_rfl,le_rfl⟩)).imp ?_
  intro t ht i
  rw [ht]
  exact closed (v.atJob i) (read a i)

structure Ruling (P : Draft J) where
  jobs : Bundle P
  columns : Answers P
  issued : Reports m p
  filed : Filed (Draft.judged (translate jobs) (read columns)) issued

noncomputable def Ruling.view (z : Ruling P) := Draft.judged (translate z.jobs) (read z.columns)

variable {Q : Depot A m (Channel p) Unit}

@[macro_inline] def finish (q : Display Q c b) (v : Bundle P)
    (hy : Directory.Table P y) (hc : 256 ≤ c) :
    FF' (Draft.finish Q (translate v)) (read (P:=P)) c (153*m+b+204) := by
  let t := needs v.data
  have ht := needs_ok v
  unfold Draft.finish Flow.aux
  apply FF'.pad
  apply FF'.charge t (b:=150*m+188) ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩
  apply FF'.keep (q.access ht.val)
  apply ((all A v hy ht.val).play.mono hc le_rfl).bind (b':=2)
  · intro z
    exact FF'.send (view:=read (P:=P)) z EC.fst
  · omega

@[macro_inline] def file (A : Wire) (v : Bundle P) (a : Answers P) :
    FF' (Flow.label (A:=A) (Draft.judged (translate v) (read a)))
      Ruling.view c (2+fillW m 20+1) :=
  let h := emitted v a
  FF'.charge (emit v.data a.data) ⟨h.work,Nat.eq_zero_of_le_zero h.peak⟩
    (FF'.label (view:=Ruling.view) ⟨v,a,_,h.val⟩)

end Screening
end Rank2.UniformForest
