import Rank2.OnlineLocal.Directory
import Rank2.OnlineLocal.Append
import Rank2.OnlineLocal.Range
import Rank2.OnlineLocal.Compose
import Rank2.Auto.Emit

/-! Construct the component plan. One test per vertex suffices
to finance traversal of the two ordinal loops. -/
set_option autoImplicit false
namespace Rank2.Online.EF'
variable {A B : Wire} {I J α : Type} {p : Large.Flow A B α}
  {view : I → α} {out : J → α} {c b : ℕ}

@[macro_inline] def changeView (e : EF' p view c b) (f : I → J)
    (he : ∀ i, out (f i) = view i) : EF' p out c (b+1) where
  run h x :=
    let t := e.run h x
    ⟨(f t.val.1,t.val.2),t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,w,ht,hr,hp⟩ := e.ok h hx
    exact ⟨s,w,by simp only [he,ht],hr,hp.charge (by decide)⟩
  same := fun h g x => ⟨congrArg (fun t => (f t.1,t.2)) (e.same h g x).1,
    congrArg (·+16) (e.same h g x).2⟩

end Rank2.Online.EF'

namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Local.Round.Yard
variable {m : ℕ}

def header (i : Fin m) : EC (mark i) 64 0 := by emit_ec

def entry (i : Line m) : EC (Yard.zero i) 64 0 := by emit_ec

def setupAt (m : ℕ) : EC (setup m) 64 16 := by emit_ec

def pushAt (i j : Fin m) : EC (push i j) 64 16 := by emit_ec

def pushed (R : Routing m) (s : Directory m) (i : Fin m) (a : Fin 2) :
    EF' (Large.Flow.exec (push i (R.spec.root (i,a)).1) (Yard.add s.spec i (R.spec.root (i,a)).1))
      Directory.spec 64 (4*price m+toll m+136) := by
  let r := R.get (i,a)
  let j := r.val.1
  let t := s.add i j
  let u := EF'.charge r (R.get_cost (i,a)) (EF'.charge t (s.add_cost i j)
    (EF'.exec (view:=Directory.spec) (pushAt i j) t.val))
  exact u.relabel (by rw [show t.val.spec = _ from s.add_spec i j];rfl) |>.pad (by omega)

def yardFee (m : ℕ) := 4*price m+toll m+256

def stepAt (R : Routing m) (s : Directory m) (i : Fin m) :
    EF' (Yard.step R.spec s.spec i) Directory.spec (yardFee m) 0 := by
  have hm : 64 ≤ yardFee m := by unfold yardFee;omega
  have ht : 4*price m+toll m+136+1 ≤ yardFee m := by unfold yardFee;omega
  unfold Yard.step
  exact EF'.test ((entry (i,0)).mono hm le_rfl)
    (fun _ => EF'.test ((entry (i,1)).mono hm le_rfl) (fun _ => EF'.ret s)
      (fun _ => (pushed R s i 1).mono hm le_rfl) (by omega))
    (fun _ => (pushed R s i 0).mono hm le_rfl) (by omega)

def loadAt (R : Routing m) :
    EF' (load R.spec (List.finRange m)) Directory.spec (yardFee m+1) 1 :=
  rangeLoop m (P:=fun l => EF' (load R.spec l) Directory.spec (yardFee m+1) 1)
    (fun _ => (EF'.ret (view:=Directory.spec) (Directory.empty m)).relabel
      (by rw [load,Directory.spec_empty]))
    (fun i l ih => (ih ()).append (f:=fun s => Yard.step R.spec s i) (stepAt R · i)
      (fun _ => (Must.start _ _).pays) le_rfl)

abbrev Selected (m n : ℕ) := {l : List (Fin m) // l.length ≤ n}

def headsAt (m : ℕ) :
    EF' (readHeads (List.finRange m)) (@Subtype.val _ (fun l : List (Fin m) => l.length ≤ m)) 64 2 := by
  let h := rangeLoop m (P:=fun l => EF' (readHeads l)
    (@Subtype.val _ (fun r : List (Fin m) => r.length ≤ l.length)) 64 1)
    (fun _ => EF'.ret (view:=@Subtype.val _ (fun r : List (Fin m) => r.length ≤ 0)) ⟨[],le_rfl⟩)
    (fun i l ih => by
      rw [readHeads]
      exact (EF'.test (view:=@Subtype.val _ (fun r : List (Fin m) => r.length ≤ l.spec.length+1))
        (b:=2) (d:=2) (header i)
        (fun _ => (ih ()).map (out:=@Subtype.val _ (fun r : List (Fin m) => r.length ≤ l.spec.length+1)) (f:=List.cons i)
          (fun r => ⟨i::r.val,Nat.succ_le_succ r.property⟩) (fun _ => rfl))
        (fun _ => (ih ()).changeView (out:=@Subtype.val _ (fun r : List (Fin m) => r.length ≤ l.spec.length+1))
          (fun r => ⟨r.val,r.property.trans (Nat.le_succ _)⟩) (fun _ => rfl))).pad)
  exact h.changeView (out:=@Subtype.val _ (fun r : List (Fin m) => r.length ≤ m))
    (fun r => ⟨r.val,by simpa using r.property⟩) (fun _ => rfl)

abbrev Roll (m : ℕ) := Directory m × Selected m m
noncomputable def plan (z : Roll m) : Plan m := (z.1.spec.start,z.2.val)

def planAt (R : Routing m) :
    EF' (Yard.compile R.spec) plan (yardFee m+1) 27 := by
  have hm : 64 ≤ yardFee m+1 := by unfold yardFee;omega
  let z := (loadAt R).bind (out:=plan)
    (f:=fun u => (readHeads (List.finRange m)).map (Prod.mk u.start))
    (fun u => ((headsAt m).mono hm le_rfl).map (Prod.mk u) (fun _ => rfl))
  exact z.onData ((setupAt m).mono hm le_rfl)

end Rank2.OnlineLocal.Visit
