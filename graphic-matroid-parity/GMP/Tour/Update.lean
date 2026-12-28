import GMP.Tour.Locate

/-!
# The full movement program

Converting original ids, locating both old ranks, swapping the indicated
successors and building both directories are charged on a single run.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

def update (lookup : Digit) (ids : Array ℕ) (V L bits : ℕ) :=
  Cost.bind (names V ids) fun a =>
  Cost.bind (locate lookup a) fun positions =>
  exchange positions L bits

private theorem checkedPipeline {E F : Type} [Field F] [DecidableEq F]
    {s : E → Run Points} {f : E → Points → Run Points} {g : E → Points → Run Atlas}
    (one : Checked F (fun z => keep z (s z)))
    (two : Checked F (fun z : E × Points => keep z (f z.1 z.2)))
    (three : Checked F (fun z : (E × Points) × Points => keep z (g z.1.1 z.2))) :
    Checked F (fun z => keep z (Cost.bind (s z) (fun a => Cost.bind (f z a) (g z)))) := by
  have mv : Move F (fun z : (E × Points) × Points => z.1.1) := by certify_cost
  exact .pipe one (.pipe two (checkedKeepMove three mv))

theorem checkedUpdate {E F : Type} [Field F] [DecidableEq F]
    {lookup : E → Digit} {ids : E → Array ℕ} {V L bits : E → ℕ}
    (read : RankReader F lookup) (hi : View F ids) (hv : View F V)
    (hl : View F L) (ht : View F bits) :
    Checked F (fun z => keep z (update (lookup z) (ids z) (V z) (L z) (bits z))) := by
  have one := checkedNames hv hi
  have two := checkedLocate read
  have next := checkedExchange (E := (E × Points) × Points) (.snd .arg)
    (.comp (.fst (.fst .arg)) hl) (.comp (.fst (.fst .arg)) ht)
  exact checkedPipeline (s := fun z => names (V z) (ids z))
    (f := fun z => locate (lookup z)) (g := fun z p => exchange p (L z) (bits z))
    one two next

def updateWork (bits c q : ℕ) :=
  58+17*q+q*(2*c+11)+139*(2*q+1)+bits*(126+144*(2*q+1))

variable {n m bits c : ℕ} {G : Instance (Fin n) (Fin m)} {ids : Array ℕ}
    {rot rank : ℕ → ℕ} {old fresh : ℕ → Bool} {f : Digit}

private theorem pipeline {n m bits c : ℕ} {G : Instance (Fin n) (Fin m)}
    {ids : Array ℕ} {rot rank : ℕ → ℕ} {old fresh : ℕ → Bool}
    (r : Realizes G old rot rank) (tree : Spanning (n+1) (2*m+n) (home G) fresh)
    (ed : Edits (2*m+n) old fresh ids)
    (start : Run Points) (loc : Points → Run Points) (perform : Points → Run Atlas)
    (one : Named (n+1) ids start.1 ∧ start.2 ≤ 5+17*ids.size)
    (two : ∀ a, Changes (room n m) n (rot ∘ partner (n+1) old)
      (rot ∘ partner (n+1) fresh) a →
      Located rank a (loc a).1 ∧ (loc a).2 ≤ 5+a.size*(2*c+11))
    (three : ∀ a p, Changes (room n m) n (rot ∘ partner (n+1) old)
      (rot ∘ partner (n+1) fresh) a → Located rank a p →
      let z := perform p
      let k := 2*a.size+1
      (∃ after, Ordered (room n m) n (rot ∘ partner (n+1) fresh) after ∧
         Maps (room n m) rank after z.1) ∧ z.1.1.size = k ∧
      (∀ x, Mark z.1.1 x ↔ x = 0 ∨ ∃ y, altered p y ∧ x = y+1) ∧
      z.2 ≤ 46+139*k+bits*(126+144*k)) :
    let z := Cost.bind start fun a => Cost.bind (loc a) perform
    (∃ after, Realizes G fresh rot after ∧ Maps (room n m) rank after z.1) ∧
      z.1.1.size = 2*ids.size+1 ∧ z.2 ≤ updateWork bits c ids.size := by
  obtain ⟨namesOk,c₁⟩ := one
  have change := namesOk.changes ed tree r.rotation (Nat.lt_succ_self n)
  obtain ⟨placed,c₂⟩ := two _ change
  obtain ⟨⟨after,next,maps⟩,sz,_,c₃⟩ := three _ _ change placed
  rw [namesOk.size] at sz c₂ c₃
  refine ⟨⟨after,⟨tree,r.rotation,next⟩,maps⟩,sz,?_⟩
  simp only [Cost.bind,updateWork]
  omega

theorem update_spec (r : Realizes G old rot rank)
    (tree : Spanning (n+1) (2*m+n) (home G) fresh)
    (ed : Edits (2*m+n) old fresh ids) (read : ReadsRank (room n m) c f rank)
    (small : room n m ≤ 2^bits) :
    let z := update f ids (n+1) (room n m) bits
    (∃ after, Realizes G fresh rot after ∧ Maps (room n m) rank after z.1) ∧
      z.1.1.size = 2*ids.size+1 ∧ z.2 ≤ updateWork bits c ids.size := by
  exact pipeline (bits := bits) (c := c) r tree ed (names (n+1) ids) (locate f)
    (fun p => exchange p (room n m) bits) (names_spec (n+1) ids)
    (fun _ change => locate_spec read change)
    (fun _ _ change placed => change.exchange r.ordered placed small)

end GMP.Tour
