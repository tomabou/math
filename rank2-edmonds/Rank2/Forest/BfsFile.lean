import Rank2.Forest.BfsInput

/-! The record sweep compiled into explicit reads, comparisons and
writes. It operates on the labels computed by the search itself. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
open Code Run

abbrev RecordW (m : ℕ) := Both Flag (Both (Plug m) (Plug m))
abbrev Entries (m : ℕ) := Table (Fin m) (RecordW m)
abbrev Keyed (m : ℕ) := Both (File m) (Labels m)
abbrev Stage (m : ℕ) := Both (Keyed m) (Entries m)
abbrev Summary (m : ℕ) := Both (Labels m) (Entries m)

def put (a : Advice m) := (a.keep,a.locked,a.outer)
def readings (f : Bfs.Labels m) (l : Ledger m) :=
  (fun v => card (f v),fun v => put (l v))

def key (z : Sheet m) (f : Bfs.Labels m) := (fun v => encode (z v),fun v => card (f v))
def data (z : Sheet m) (f : Bfs.Labels m) (l : Ledger m) := (key z f,fun v => put (l v))

def fresh (m : ℕ) : Code (Keyed m) (Entries m) :=
  .tab fun v => .pair (.flag true) (.pair (.pair (.flag false) (.addr v))
    (.pair (.flag false) (.addr v)))

def info (v : Fin m) : Code (Stage m) (Fields m) := .atIdx (.seq .fst .fst) v

def find (p : Code (Stage m) (Site m)) : Code (Stage m) (Site m) :=
  .seq (.seq (.read (.seq .fst .snd) p) .snd) .fst

def entry (v : Fin m) : Code (Stage m) (RecordW m) := .read .snd (find (.addr v))

def keep (v : Fin m) : Code (Stage m) Flag :=
  let first : Code (Stage m) (Fields m) := .read (.seq .fst .fst) (find (.addr v))
  let dest := ((first.seq .fst).seq .fst).seq .snd
  let origin := (((info v).seq .fst).seq .fst).seq .snd
  let live := (((info v).seq .fst).seq .fst).seq .fst
  bothTrue ((entry v).seq .fst) (bothTrue live (same origin dest))

def recordLock (v : Fin m) : Code (Stage m) (Plug m) :=
  .cond ((((info v).seq .fst).seq .snd).seq .snd)
    (.pair (.flag true) (.addr v)) (.seq (.seq (entry v) .snd) .fst)

def recordOuter (v : Fin m) : Code (Stage m) (Plug m) :=
  let offered := (((info v).seq .snd).seq .fst).seq .fst
  let other := (((info v).seq .snd).seq .snd).seq .snd
  .cond (bothTrue offered (apart (find other) (find (.addr v))))
    (.pair (.flag true) (.addr v)) (.seq (.seq (entry v) .snd) .snd)

def memo (v : Fin m) : Code (Stage m) (RecordW m) :=
  .pair (keep v) (.pair (recordLock v) (recordOuter v))

def append (v : Fin m) : Code (Stage m) (Entries m) :=
  .write .snd (find (.addr v)) (memo v)

def collect : List (Fin m) → Code (Keyed m) (Entries m)
  | [] => fresh m
  | v :: l => .keep (collect l) (append v)

def solve {A : Wire} (z : Sheet m) : Code A (Summary m) :=
  .seq (load z) (.seq (.pair .arg (.seq (issue m) (search m)))
    (.pair .snd (collect (List.finRange m))))

variable {K : Type} [Field K] [DecidableEq K] (g : Gauge K)
    (z : Sheet m) (f : Bfs.Labels m) (l : Ledger m) (v : Fin m)

theorem keep_ok :
    Meets ((keep v).run (height g) (data z f l))
      ((l (f v).root).keep && stay z f v) 27 0 := by
  let first : Code (Stage m) (Fields m) := .read (.seq .fst .fst) (find (.addr v))
  have hd : Meets ((((first.seq .fst).seq .fst).seq .snd).run (height g) (data z f l))
      (z (f v).root).home 3 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ho : Meets (((((info v).seq .fst).seq .fst).seq .snd).run (height g) (data z f l))
      (z v).home 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets (((((info v).seq .fst).seq .fst).seq .fst).run (height g) (data z f l))
      (z v).live 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hk : Meets (((entry v).seq .fst).run (height g) (data z f l))
      (l (f v).root).keep 3 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact bothTrue_meets hk (bothTrue_meets hv (same_ok ho hd))

theorem lock_ok :
    Meets ((recordLock v).run (height g) (data z f l))
      (if (z v).locked then (true,v) else (l (f v).root).locked) 6 0 := by
  refine choose_ok (a := 2) (b := 2) (c := 3) ?_ ?_ ?_ <;> exact ⟨rfl,le_rfl,le_rfl⟩

theorem outer_ok :
    Meets ((recordOuter v).run (height g) (data z f l))
      (if out z f v then (true,v) else (l (f v).root).outer) 28 0 := by
  let other := (((info v).seq .snd).seq .snd).seq .snd
  have ho : Meets (((((info v).seq .snd).seq .fst).seq .fst).run (height g) (data z f l))
      (z v).offered 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu : Meets ((find other).run (height g) (data z f l))
      (f (z v).b).root 3 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets ((find (Code.addr (A := Stage m) v)).run (height g) (data z f l))
      (f v).root 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine choose_ok (b := 2) (c := 3) (bothTrue_meets ho (apart_ok hu hv)) ?_ ?_ <;>
    exact ⟨rfl,le_rfl,le_rfl⟩

theorem append_ok :
    Meets ((append v).run (height g) (data z f l))
      (fun i => put (gatherAt z f v l i)) 64 0 := by
  let r := (f v).root
  let a := l r
  let y : Advice m := ⟨a.keep && stay z f v,
      if (z v).locked then (true,v) else a.locked,
      if out z f v then (true,v) else a.outer⟩
  have hm : Meets ((memo v).run (height g) (data z f l)) (put y) 61 0 :=
    pair_meets (keep_ok ..) (pair_meets (lock_ok ..) (outer_ok ..))
  have he : (fun i => put (gatherAt z f v l i)) =
      Function.update (fun i => put (l i)) r (put y) := by
    funext i
    change put (Function.update l r y i) = _
    by_cases hi : i = r <;> simp [hi]
  rw [he]
  have hp : Meets ((find (Code.addr (A := Stage m) v)).run (height g) (data z f l))
      r 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  unfold append
  rw [Code.run]
  simp only [Meets,Run.bind,hp.1,hm.1,Code.run,Run.pure,Run.step]
  exact ⟨rfl,by have := hp.2.1; have := hm.2.1; omega,by
    have := hp.2.2; have := hm.2.2; omega⟩

theorem collect_ok (ls : List (Fin m)) :
    Meets ((collect ls).run (height g) (key z f))
      (fun i => put ((ls.foldr (gatherAt z f) (Bfs.blank m)) i)) (7*m+64*ls.length) 0 := by
  induction ls with
  | nil =>
    rw [collect,fresh]
    refine (Code.tab_meets (w := 5) (b := 0) ?_).weaken (by simp; omega) le_rfl
    intro i
    exact ⟨rfl,le_rfl,le_rfl⟩
  | cons v ls ih =>
    exact (keep_meets ih (append_ok g z f _ v)).weaken (by rw [List.length_cons]; omega) le_rfl

theorem solve_ok {A : Wire} (x : A K) :
    Meets ((solve z).run (height g) x)
      (readings (inspect z) (gather z (inspect z))) (390*m+3) 0 := by
  have hp := seq_meets (issue_ok g z) (search_ok (height g) _)
  have hx : Meets ((Code.arg (A := File m)).run (height g) (fun v => encode (z v)))
      (fun v => encode (z v)) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hy : Meets ((Code.snd (A := File m) (B := Labels m)).run
      (height g) (key z (inspect z))) (fun v => card (inspect z v)) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (seq_meets (load_ok g z x) (seq_meets (pair_meets hx hp)
    (pair_meets hy (collect_ok g z _ _)))).weaken (by rw [List.length_finRange]; omega) le_rfl

end Device

end Rank2.Forest.Bfs
