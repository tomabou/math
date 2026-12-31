import Rank2.Large.Order
import Rank2.Large.Batches

/-! Run each batch once and account for the exact change of the
shelf potential across the entire level. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Bank LevelKernels Scheme

variable {d m a b h l s f v n w H G k : ℕ} {I J K O B T : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype B] [Online.Address B] [Fintype T] [Online.Address T]
  [DecidableEq B] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {z : Fin d → K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {c : Batches m B k}
  {F : Labels B m} {U : B → Finset J} {P Z : Matrix (Line m) (Line m) K}
  {L : Matrix O (Line m) K} {u : LevelKernels d m a s T}
  {y : Shelf B T K m s} {S : B → Finset T} {R : Matrix (Line m) T K}

structure Available (c : Batches m B k) (n : ℕ) (p : Zones (Fin m)) (x : Snapshot α K)
    (F : Labels B m) (U : B → Finset J) (P Z : Matrix (Line m) (Line m) K)
    (g : Gauge K) (v : ℕ) : Prop where
  back : ∀ j, Background p x (c.cells p j) (F j) P Z g v
  right : ∀ j, Seen (U j) (space x.Rᵀ (c.right p α j))
  room : ∀ j, Room n p α (c.block j) (U j)

abbrev Lineup (α : Site m I J) (d s : ℕ) (B T O : Type) := Both (Layer B T m s) (α.Job d O)

def runList (q : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (c : Batches m B k) (p : Zones (Fin m)) (F : Labels B m) (U : B → Finset J)
    (O : Type) [Fintype O] [Online.Address O] :
    List B → Labels B m → Flow (α.Lineup d s B T O) (α.Lineup d s B T O) (BatchStatus B m O)
  | [],J₀ => .ret (J₀,none)
  | j::l,J₀ =>
    ((issue q u α p (c.block j) (F j) (U j) O J₀).withData .arg
      (fun _ => .pair .snd (.seq .fst .snd))).bind fun r =>
      (runList q u α c p F U O l r.1).map fun r' => (r'.1,combine r.2 r'.2)

def blockCost (u : LevelKernels d m a s T) (w k f t : ℕ) :=
  issuePrice u w + k*requestCost u f t

set_option maxHeartbeats 600000 in

omit [Online.Address T] in
theorem runList_ok (q : Scheme n w H G) (hs : Reach.Structure) (hr : u.Ready g b v z R)
    (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Available c n p x F U P Z g v)
    (hy : y.Ready g u.N v R p S) (hy' : Recorded e y.V) (t : List B) :
    ∃ y' : Shelf B T K m s, ∃ o,
      y.Grows y' ∧ y'.Ready g u.N v R p S ∧ Recorded e y'.V ∧
      Reviewed p e x.center Z L y'.V (c.union t) o ∧
      Flow.Holds (runList q u α c p F U O t y.J) (height g)
        (y.tape,x.job L z P) (y'.tape,x.job L z P) (y'.J,o)
        (t.length*blockCost u w k f (Fintype.card B) + Shelf.tally u.N u.t a S S y y')
        (blockPeak u b h v n H G) := by
  induction t generalizing y with
  | nil =>
    refine ⟨y,none,.refl _,hy,hy',?_,?_⟩
    · intro i hi; simp [Batches.union] at hi
    · rw [runList]
      exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons i t ih =>
    obtain ⟨y₁,o₁,hg₁,h₁,h₁',ht₁,hw₁⟩ := issue_ok q hs hr hf (hb.back i)
      (hb.right i) (hb.room i) hy hy'
    obtain ⟨y₂,o₂,hg₂,h₂,h₂',ht₂,hw₂⟩ := ih h₁ h₁'
    have h₀ : Meets ((Code.arg : Code (α.Lineup d s B T O) _).run (height g)
        (y.tape,x.job L z P)) (y.tape,x.job L z P) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    have hx := hw₁.withData (g := fun _ => .pair .snd (.seq .fst .snd)) h₀
      (z := (y₁.tape,x.job L z P)) (k := 0) (c := 0) ⟨rfl,le_rfl,le_rfl⟩
    rw [runList,c.union_cons]
    refine ⟨y₂,_,hg₁.trans hg₂,h₂,h₂',ht₁.both ht₂ hg₂.sub,Flow.Holds.weaken
      (Flow.Holds.bind hx (hw₂.map fun r => (r.1,combine o₁ r.2))) ?_ (by omega)⟩
    rw [List.length_cons,Nat.succ_mul]
    have he := Shelf.tally_chain u.N u.t a S hg₁ hg₂
    have hh := Nat.mul_le_mul_right (requestCost u f (Fintype.card B)) (c.size i)
    unfold blockCost
    omega

def runAll (q : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (c : Batches m B k) (p : Zones (Fin m)) (F : Labels B m) (U : B → Finset J)
    (O : Type) [Fintype O] [Online.Address O] (J₀ : Labels B m) :=
  runList q u α c p F U O (Online.ordered univ) J₀


omit [Online.Address T] in
theorem runAll_ok (q : Scheme n w H G) (hs : Reach.Structure) (hr : u.Ready g b v z R)
    (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Available c n p x F U P Z g v)
    (hy : y.Ready g u.N v R p S) (hy' : Recorded e y.V) :
    ∃ y' : Shelf B T K m s, ∃ o,
      y.Grows y' ∧ y'.Ready g u.N v R p S ∧ Recorded e y'.V ∧
      Reviewed p e x.center Z L y'.V univ o ∧
      Flow.Holds (runAll q u α c p F U O y.J) (height g)
        (y.tape,x.job L z P) (y'.tape,x.job L z P) (y'.J,o)
        (Fintype.card B*blockCost u w k f (Fintype.card B) + Shelf.tally u.N u.t a S S y y')
        (blockPeak u b h v n H G) := by
  simpa only [runAll,Batches.union_all,Online.length_ordered,card_univ] using
    runList_ok q hs hr hf hb hy hy' (Online.ordered univ)

end Rank2.Large.Site
