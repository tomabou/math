import Rank2.Large.Order
import Rank2.Large.Traverse

/-! Resolve a search at the first level, with its fixed zero
predecessor chart. Build the final set of labels by an explicit
scan of the trace and of each stored group list. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter LevelKernels Layers Bank

variable {d m a b h k s l n w H G v f q : ℕ} {I J K O B : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype B] [Online.Address B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {z : Fin d → K}
  {V : Submodule K (Line m → K)} {L : Matrix O (Line m) K} {A : Matrix Unit (Line m) K}
  {u : LevelKernels d m a s (AddrSet (Line m) I)}
  {C : Batches m B k} {U : B → Finset J} {W : Wire} {o : Answer m}
  {y : Layers B (AddrSet (Line m) I) K m s q}

def Discovered (p : Zones (Fin m)) (L : Matrix O (Line m) K)
    (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K)
    (V : Submodule K (Line m → K)) (size : ℕ) : Option (Finset (Fin m)) → Prop
  | none => Rows L V
  | some S => S ⊆ p.active ∧ S.card ≤ size ∧ ¬ Passive L C R S

def inList (p : Zones (Fin m)) (t : List (Fin m)) (i : Fin m) : Code W Flag :=
  anyAllL (fun j => anyAllL (fun k => Flow.matchKey k i) (Online.ordered (p.group j))) t

def price (a q : ℕ) := q*(a*(8+2)+1+2)+1

theorem inList_ok (hp : p.Valid a) {t : List (Fin m)} (ht : t.length ≤ q) (i : Fin m)
    (g : Gauge K) (x : W K) :
    Tests (inList p t i) (height g) x (i ∈ traceSet p t) (price a q) 0 := by
  have h (j : Fin m) :
      Tests (anyAllL (fun k => Flow.matchKey k i) (Online.ordered (p.group j)))
        (height g) x (i ∈ p.group j) (a*(8+2)+1) 0 := by
    have hh := anyAllL_spec (fun k => Flow.matchKey_ok k i (height g) x) (Online.ordered (p.group j))
    rw [Online.length_ordered] at hh
    exact (hh.iff (by simp)).weaken (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (hp.size j)) _) le_rfl
  exact ((anyAllL_spec h t).iff (by simp [traceSet,Zones.cover,mem_biUnion])).weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _) le_rfl

def extract (p : Zones (Fin m)) : Answer m → Flow W W (Option (Finset (Fin m)))
  | .found t => (Flow.collectAll (inList p t)).map fun t => some t.toFinset
  | _ => .ret none

omit [Fintype J] [Online.Address J] [DecidableEq J] [Online.Address O] in
theorem extract_ok {R : Matrix (Line m) J K} {C : Matrix (Line m) (Line m) K}
    (hp : p.Valid a) (hs : Solved p L C R 0 V A o) (hr : Priced g q h A o)
    (x : W K) :
    ∃ r, Discovered p L C R V (q*a) r ∧
      Flow.Holds (extract p o) (height g) x x r (m*(price a q+2)) 0 := by
  cases o with
  | pass =>
    exact ⟨none,(hs.resolve_right (fun h => h)).2,
      Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) le_rfl⟩
  | found t =>
    have hh := hs.resolve_left (fun h => by cases h.1)
    have hw := (Flow.collectAll_spec (fun i => inList_ok hp (t := t) hr i g x)).map
      (fun t => some t.toFinset)
    rw [Fintype.card_fin,Flow.orderedPart_finset] at hw
    exact ⟨some (traceSet p t),⟨hh.1,(trace_size hp t).trans (Nat.mul_le_mul_right _ hr),hh.2⟩,hw⟩
  | seeking i t =>
    exact ((hs.resolve_left (fun h => by cases h.1)).1 rfl).elim

abbrev Log (B : Type) (m n : ℕ) := MasksAt B m n × Option (Finset (Fin m))

def search (k' : Scheme n w H G) (u : LevelKernels d m a s (AddrSet (Line m) I))
    (α : Site m I J) (C : Batches m B k) (p : Zones (Fin m))
    (U : B → Finset J) (O : Type) [Fintype O] [Online.Address O] (M : MasksAt B m q) :
    Flow (α.Gate d s B (AddrSet (Line m) I) O q) (Tape B (AddrSet (Line m) I) m s q)
      (Log B m q) :=
  ((recur k' u α C p U O M (fun _ => univ)).post (fun _ => .fst)).bind fun y =>
    (extract p y.2).map fun o => (y.1,o)

def searchCost {T : Type} [Fintype T] [Online.Address T] (u : LevelKernels d m a s T) (w k f t q : ℕ) :=
  (q+1)*perLevel u w k f t + m*(price a q+2)

set_option maxHeartbeats 600000 in

theorem search_ok (k' : Scheme n w H G) (hs : Reach.Structure)
    (hr : u.Ready g b v z (raw x.C x.L))
    (hf : Capacity u n w p e x 0 L g f h l v)
    (hb : RightRoom C n p x U)
    (hy : Layers.Sound g u.N v (raw x.C x.L) p (C.registry p α) e y) :
    ∃ y' o, Grows y y' ∧ Layers.Sound g u.N v (raw x.C x.L) p (C.registry p α) e y' ∧
      Discovered p L x.center x.right (common y') (q*a) o ∧
      Flow.Holds (search k' u α C p U O (masks y)) (height g)
        (tape y,x.job L z 0) (tape y') (masks y',o)
        (searchCost u w k f (Fintype.card B) q +
          Layers.tally u.N u.t a (C.registry p α) (C.registry p α) y y')
        (wall u n H G b h v q) := by
  obtain ⟨y',A,o,hg,hy',ho,hp,h₁⟩ := recur_ok k' hs hr hf (hb.first g hr.bound) hy
  rw [hf.right] at ho
  obtain ⟨r,hdis,h₂⟩ := extract_ok hf.survey.valid ho hp
    (W := Tape B (AddrSet (Line m) I) m s q) (tape y')
  have ha : Meets ((Code.fst : Code (Arrival B (AddrSet (Line m) I) m s q) _).run
      (height g) (tape y',A)) (tape y') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh := (h₁.post (f := fun _ => .fst) ha).bind
    (f := fun y => (extract p y.2).map fun o => (y.1,o))
    (h₂.map (fun r => (masks y',r)))
  exact ⟨y',r,hg,hy',hdis,hh.weaken (by unfold spent searchCost; omega) (by omega)⟩

end Rank2.Large.Site
