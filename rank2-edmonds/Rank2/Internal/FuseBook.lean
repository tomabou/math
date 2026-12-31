import Rank2.Internal.FuseRun

/-! The dropped root is exactly the address at which the raw coefficient
and source record are stored. Taking the branch with no change requires
neither a table scan nor a store. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Fuse
open Flat Large Large.Flow Code Run
open Internal (Cost Low)
variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {H : Flat m K} {R : Route m} {g : Gauge K} {c : K} {t : Ends m} {d : Change m}
  {i j : Line m} {s : Bool} {L : List (Line m)} {W : Wire}

variable {σ : Type} {b : Book m σ K} {r : Clause m σ}

abbrev Source (m : ℕ) := Both (File m) Scalar

def enter (m : ℕ) : Code (Source m) (Arg m) := .pair (.seq .fst .fst) .snd

def save (d : Change m) : Code (Both (Source m) (Weights m)) (File m) :=
  .pair .snd (.write (.seq (.seq .fst .fst) .snd) (.addr d.i) (.seq .fst .snd))

def record (a : Page m σ) (r : Clause m σ) (d : Change m) (Y : Route m) : Page m σ :=
  ⟨Y,Function.update a.recs d.i (some r)⟩

def commit (a : Page m σ) (r : Clause m σ) :
    Option (Change m) → Flow (Source m) (File m) (Page m σ)
  | none => exec .fst a
  | some d => ((run a.route r.ends d).withData (enter m) fun _ => save d).map (record a r d)

def insert (a : Page m σ) (r : Clause m σ) (s : Bool) :
    Flow (Source m) (File m) (Page m σ) :=
  ((choose a.route r.ends s).runOn (enter m)).bind (commit a r)

theorem save_ok (b : Book m σ K) (d : Change m) (c : K) (g : Gauge K) (r : Clause m σ) :
    Meets ((save d).run (height g) ((b.file,c),(b.flat.applyChange r.ends c d).wt))
      (b.put r c d).file 2 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

theorem commit_ok (hr : Ready g h b.flat r.ends c) (d : Change m) :
    Holds (commit b.page r (some d)) (height g) (b.file,c)
      (b.put r c d).file (b.put r c d).page (58*m+2) (tax m h) := by
  have he : Meets ((enter m).run (height g) (b.file,c)) (b.flat.wt,c) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (((run_ok hr d).withData (g:=fun _ => save d) he
    (save_ok b d c g r)).map (record b.page r d)).weaken (by omega) (by omega)

theorem decide_ok (hr : Ready g h b.flat r.ends c) (hs : b.flat.Checks r.ends c s) :
    Holds ((choose b.page.route r.ends s).runOn (enter m)) (height g)
      (b.file,c) (b.file,c) (Local.select b.flat.toRoute r.ends s) 24 (tax m h) := by
  have he : Meets ((enter m).run (height g) (b.file,c)) (b.flat.wt,c) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ((choose_ok hr hs).runOn he).weaken le_rfl (by omega)

end Rank2.Local.Fuse
