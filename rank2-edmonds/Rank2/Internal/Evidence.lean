import Rank2.Internal.Portrait

/-! The small chart remembers the old predicted row, the three
remaining witness coordinates, and a candidate step. -/
set_option autoImplicit false
set_option maxHeartbeats 100000
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag Bundle
open Forest (Tree)

variable {m n : ℕ} {K : Type} [Field K] {M : Surface m K}
    {T : Tree (Support.all m)} {r i j : Fin m} {x : K}
    {u : Fin m → K} {v : Fin 3 → K} {S : Mid m K}

def Hint (T : Tree (Support.all m)) (M : Surface m K) (r i j : Fin m) : Prop :=
  Local (T.predicted M.mid M.rhs) M.mid M.rhs (trio r i j)

def Tracks (T : Tree (Support.all m)) (M : Surface m K)
    (r i j : Fin m) (v : Fin 3 → K) (n : ℕ) : Prop :=
  ∃ u, Phase T M.mid M.rhs u r i j n ∧ (Hint T M r i j → v = u ∘ Bundle.triple r i j)

def rotate (v : Fin 3 → K) (x : K) : Fin 3 → K := ![v 1,v 2,v 0-x]
def replace (v : Fin 3 → K) (x : K) : Fin 3 → K := ![x,v 1,v 2]
def reduce (v : Fin 3 → K) (x : K) : Fin 3 → K := ![v 0-x,v 1,v 2]

theorem update_general (M : Surface m K)
    (hs : Resolves M.mid (scales (spike r x)) S) :
    M.update r x = shape (M.out+(M.lhs*S*M.rhs) () ())
      (moveL M.mid S M.lhs) (advance M.mid S) (moveR M.mid S M.rhs) := by
  have he : M = shape M.out M.lhs M.mid M.rhs := by
    ext p q; cases p <;> cases q <;> rfl
  calc
    _ = (shape M.out M.lhs M.mid M.rhs).update r x := congrArg (fun D => Surface.update D r x) he
    _ = _ := update_eq hs _ _ _

theorem moved_mid (M : Surface m K) (hs : Resolves M.mid (scales (spike r x)) S) :
    (M.update r x).mid = advance M.mid S := by rw [update_general M hs]; rfl

theorem moved_col (M : Surface m K) (hs : Resolves M.mid (scales (spike r x)) S) :
    (M.update r x).rhs = moveR M.mid S M.rhs := by rw [update_general M hs]; rfl

theorem picture_active (T : Tree (Support.all m)) (M : Surface m K)
    (i j : Fin m) (hs : Resolves M.mid (scales (spike r x)) S) :
    Active ((picture T M r i j).update 0 x).lhs ((picture T M r i j).update 0 x).rhs (Support.all 3) ↔
      Active (moveL M.mid S (T.predicted M.mid M.rhs)) (moveR M.mid S M.rhs) (trio r i j) := by
  rw [picture,chart_update,update_eq hs]
  constructor
  · intro ha k hk
    obtain ⟨p,rfl⟩ := (triple_cover r i j k).mp hk
    exact ha p rfl
  · intro ha p _
    exact ha _ ((triple_cover r i j _).mpr ⟨p,rfl⟩)

def Retain (L N : Surface 3 K) :=
  ∀ p q, L.interaction p q ≠ 0 → N.interaction p q ≠ 0

theorem picture_keeps (T : Tree (Support.all m)) (M : Surface m K)
    (i j : Fin m) (hs : Resolves M.mid (scales (spike r x)) S) :
    Retain (picture T M r i j) ((picture T M r i j).update 0 x) ↔
      Keeps M.mid S M.rhs (trio r i j) := by
  rw [picture,chart_update,update_eq hs]
  constructor
  · intro ha k l hk hl
    obtain ⟨p,rfl⟩ := (triple_cover r i j k).mp hk
    obtain ⟨q,rfl⟩ := (triple_cover r i j l).mp hl
    exact ha p q
  · intro ha p q
    exact ha _ _ ((triple_cover r i j _).mpr ⟨p,rfl⟩) ((triple_cover r i j _).mpr ⟨q,rfl⟩)

def Seen (L : Surface 3 K) (v : Fin 3 → K) := Witness L.lhs L.mid L.rhs v

theorem start (hs : Safe T M.mid M.rhs) (hw : Seen (picture T M r i j) v) :
    Tracks T M r i j v 3 := by
  have hc := triple_cover r i j
  have hv : Witness (T.predicted M.mid M.rhs) M.mid M.rhs (extend (Bundle.triple r i j) v) :=
    (witness_iff _ _).mpr hw
  refine ⟨_,Phase.start hs (trio_le rfl rfl rfl) (hc.on v) hv,?_⟩
  intro hh
  have he := injective_three (trio_distinct hv (hc.on v) hh)
  exact funext (fun p => (covers_extend he v p).symm)

theorem rotate_ok (hu : Phase T M.mid M.rhs u r i j (n+1))
    (hh : Hint T M r i j) (hv : v = u ∘ Bundle.triple r i j)
    (hm : Move T M.mid M.rhs u (trio r i j) r x S) :
    Tracks T (M.update r x) i j r (rotate v x) n := by
  have hf := hu.rotate hh hm
  have hd := trio_distinct hu.witness hu.on hh
  refine ⟨u-spike r x,?_,?_⟩
  · rw [moved_mid M hm.regular,moved_col M hm.regular]; exact hf
  · intro _
    rw [sub_trio _ _ _ _ _ hd,hv]; rfl

theorem old_seen (hh : r ≠ i ∧ i ≠ j ∧ j ≠ r) (hu : Supported (trio r i j) u)
    (hv : v = u ∘ Bundle.triple r i j) (x : K) :
    Seen (picture T M r i j) (replace v x) ↔
      Witness (T.predicted M.mid M.rhs) M.mid M.rhs (Function.update u r x) := by
  rw [test_update hu hh,hv]; rfl

theorem sub_same (hh : r ≠ i ∧ i ≠ j ∧ j ≠ r)
    (hv : v = u ∘ Bundle.triple r i j) (x : K) :
    (u-spike r x) ∘ Bundle.triple r i j = reduce v x := by
  funext p
  fin_cases p <;> simp [Bundle.triple,reduce,hv,spike_apply,hh.1.symm,hh.2.2]

theorem new_seen (hh : r ≠ i ∧ i ≠ j ∧ j ≠ r) (hu : Supported (trio r i j) u)
    (hv : v = u ∘ Bundle.triple r i j) (hs : Resolves M.mid (scales (spike r x)) S) :
    Seen (picture T (M.update r x) r i j) (reduce v x) ↔
      Witness (T.predicted (advance M.mid S) (moveR M.mid S M.rhs))
        (advance M.mid S) (moveR M.mid S M.rhs) (u-spike r x) := by
  rw [test_on (triple_cover r i j) (injective_three hh)
    (supported_sub hu (spike_supported (trio_one ..) _)),sub_same hh hv,picture,
    moved_mid M hs,moved_col M hs]
  rfl

def Valid (L N : Surface 3 K) (v : Fin 3 → K) (x : K) :=
  Active (L.update 0 x).lhs (L.update 0 x).rhs (Support.all 3) ∧
  Retain L (L.update 0 x) ∧ Seen L (replace v x) ∧ Seen N (reduce v x)

theorem move_iff (hu : Phase T M.mid M.rhs u r i j n)
    (hh : Hint T M r i j) (hv : v = u ∘ Bundle.triple r i j) (x : K) :
    (regular M.mid (scales (spike r x)) ∧ Safe T (M.update r x).mid (M.update r x).rhs) ∧
      Valid (picture T M r i j) (picture T (M.update r x) r i j) v x ↔
      Move T M.mid M.rhs u (trio r i j) r x (step M.mid r x) := by
  have hd := trio_distinct hu.witness hu.on hh
  by_cases hr : regular M.mid (scales (spike r x))
  · have hs := of_regular hr
    rw [Valid,picture_active T M i j hs,picture_keeps T M i j hs,old_seen hd hu.on hv,
      new_seen hd hu.on hv hs,moved_mid M hs,moved_col M hs]
    exact ⟨fun h => ⟨hs,h.1.2,h.2.1,h.2.2.2.1,h.2.2.2.2,h.2.2.1⟩,
      fun h => ⟨⟨hr,h.safe⟩,h.old,h.keeps,h.current,h.next⟩⟩
  · exact iff_of_false (fun h => hr h.1.1) (fun h => hr h.regular.regular)

end Rank2.Internal.Bridge.Scene
