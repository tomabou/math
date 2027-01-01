import GeneralMatching.Data.Directory

/-! マスクと番号表の構成費用。各参照、書換えには木の高さ分の費用を払う。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def markedAt : Code ℝ (fun x : ℕ × Bits × ℕ => GM.markedAt x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary (atom (.flag false)) .getD

def bag : Code ℝ (fun x : ℕ × List ℕ => GM.bag x.1 x.2) :=
  (arg.fst.pair (arg.snd.map (arg.snd.pair (atom (.flag true))))).seq Trie.P.table

def slots : Code ℝ (fun x : ℕ × ℕ × Bits => GM.slots x.1 x.2.1 x.2.2) :=
  (arg.snd.fst.seq range).filter
    (((arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq markedAt).unary .negB)

def locate : Code ℝ (fun x : ℕ × Indices × ℕ => GM.locate x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary arg.snd.snd .getD

def existsAt {α : Type} : Code ℝ (fun x : ℕ × Trie.T α × ℕ => GM.existsAt x.1 x.2.1 x.2.2) :=
  Trie.P.get.unary .present

def numbered : Code ℝ GM.numbered := arg.map arg.snd.fst

def entries {key : Port → ℕ} (p : Code ℝ key) : Code ℝ (GM.entries key) :=
  arg.snd.map ((arg.snd.seq p).pair arg.fst.fst)

def expand {key : Port → ℕ} (p : Code ℝ key) :
    Code ℝ (fun l : Listing => l.flatMap (GM.entries key)) :=
  arg.flatMap (arg.snd.seq (entries p))

def directory {key : Port → ℕ} (p : Code ℝ key) : Code ℝ (fun x : ℕ × Listing =>
    GM.directory key x.1 x.2) :=
  (arg.fst.pair (arg.snd.seq (expand p))).seq Trie.P.table

def parents : Code ℝ (fun x : ℕ × Listing => GM.parents x.1 x.2) :=
  directory arg.fst

def owners : Code ℝ (fun x : ℕ × Listing => GM.owners x.1 x.2) :=
  directory arg.snd

theorem markedAt_time (n : ℕ) (s : Bits) (i : ℕ) : markedAt.time (n,s,i) ≤ 151*n+50 := by
  have := Trie.P.get_time (W:=ℝ) n i s
  unfold markedAt; scalar_time; omega

theorem bag_time (n : ℕ) (l : List ℕ) : bag.time (n,l) ≤ (231*n+180)*l.length+25 := by
  have ht := Trie.P.table_time (W:=ℝ) n (l.map (fun i => (i,true)))
  have map := map_le (Γ:=ℕ × List ℕ) (W:=ℝ) arg.snd
    (arg.snd.pair (atom (.flag true))) (n,l) 5 (by intros; scalar_time; omega)
  unfold bag
  simp only [List.length_map,Nat.add_mul,snd,fst,arg,time_seq,time_atom,time_pair,Op.steps] at *
  omega

theorem locate_time (n : ℕ) (s : Indices) (i : ℕ) : locate.time (n,s,i) ≤ 151*n+55 := by
  have := Trie.P.get_time (W:=ℝ) n i s
  unfold locate; scalar_time; omega

theorem existsAt_time {α : Type} (n : ℕ) (s : Trie.T α) (i : ℕ) :
    existsAt.time (n,s,i) ≤ 151*n+50 := by
  have := Trie.P.get_time (W:=ℝ) n i s
  unfold existsAt; scalar_time; omega

theorem slots_time (n k : ℕ) (s : Bits) : slots.time (n,k,s) ≤ (151*n+180)*k+40 := by
  unfold slots
  apply le_trans (filter_le _ _ _ (151*n+90) ?_)
  · have := range_time (W:=ℝ) k
    scalar_time; simp only [List.length_range,Nat.add_mul]; omega
  · intro i _
    have := markedAt_time n s i
    scalar_time; omega

theorem numbered_time (l : Listing) : numbered.time l ≤ 50*l.length+10 := by
  unfold numbered
  apply le_trans (map_le _ _ _ 6 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem entries_time {key : Port → ℕ} (p : Code ℝ key) (k : ∀ i, p.time i ≤ 5)
    (x : Named) : (entries p).time x ≤ 70*x.2.length+10 := by
  unfold entries
  apply le_trans (map_le _ _ _ 25 ?_)
  · scalar_time; omega
  · intro i _
    have := k i
    scalar_time; omega

theorem expand_time {key : Port → ℕ} (p : Code ℝ key) (k : ∀ i, p.time i ≤ 5)
    (l : Listing) : (expand p).time l ≤ 70*l.length+110*cells l+10 := by
  unfold expand
  apply le_trans (flatMap_pay _ _ _ 18 70 ?_)
  · scalar_time; rw [size_flat]; omega
  · intro a _
    have := entries_time p k a
    scalar_time; rw [GM.entries,List.length_map]; omega

theorem directory_time {key : Port → ℕ} (p : Code ℝ key) (k : ∀ i, p.time i ≤ 5)
    (n : ℕ) (l : Listing) :
    (directory p).time (n,l) ≤ (231*n+220)*cells l+70*l.length+40 := by
  have := expand_time p k l
  have h := Trie.P.table_time (W:=ℝ) n (l.flatMap (GM.entries key))
  rw [size_flat] at h
  unfold directory
  scalar_time; simp only [Nat.add_mul] at h ⊢; omega

theorem parents_time (n : ℕ) (l : Listing) :
    parents.time (n,l) ≤ (231*n+220)*cells l+70*l.length+40 :=
  directory_time _ (by intros; scalar_time; omega) _ _

theorem owners_time (n : ℕ) (l : Listing) :
    owners.time (n,l) ≤ (231*n+220)*cells l+70*l.length+40 :=
  directory_time _ (by intros; scalar_time; omega) _ _

end
end GM.P
