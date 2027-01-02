import NR53.Profit

/-! W.3. Choose the common endpoint or the different endpoints of rule 3,
and attach the resulting exact gain to a prefix of W.4. -/
set_option autoImplicit false
namespace NR53.Locations
open Finset
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w c : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B K Z : Selection p} {S : Selection r} {k : Fin v} {d : ℕ}
  {f u : Fin v → ℕ}

def Maxima (G : Locations r e v) (A : Mat F r p) (w : Fin p → ℤ)
    (D : Prices r e) (B : Selection p) (S : Selection r) (f : Fin v → ℕ) :=
  ∀ k ∈ G.pick S, G.Critical A w D B S k (f k)

theorem available (h : (G.nodes S).Reduced S.card) (k : Fin v) :
    (G.star k).Nonempty ∨ ∃ i ∈ S, G.site i = k := by
  by_cases a : 1 < v
  · exact Or.inl (card_pos.mp (h.positive a k))
  obtain ⟨i,hi⟩ := card_pos.mp h.active
  exact Or.inr ⟨i,hi,Fin.ext (by omega)⟩

theorem all_endpoints (g : G.Fits D) (a : Coherent D S)
    (h : Feasible A (markedCost c Z) D B S) (done : Exhausted A (markedCost c Z) D B S)
    (full : Completed A K ∅) (red : (G.nodes S).Reduced S.card) :
    ∃ f, G.Maxima A (markedCost c Z) D B S f := by
  have H (k : Fin v) := endpoint g a h done full (available red k)
  obtain ⟨f,u⟩ := Classical.axiomOfChoice H
  exact ⟨f,fun k _ => u k⟩

theorem Maxima.minimum (lim : G.Maxima A w D B S f) (red : (G.nodes S).Reduced S.card) :
    ∃ k ∈ G.pick S, 0 < f k ∧ ∀ i ∈ G.pick S, f k ≤ f i := by
  obtain ⟨k,hk,small⟩ := exists_min_image (G.pick S) f (Sites.nonempty red)
  exact ⟨k,hk,(lim k hk).pos,small⟩

theorem Maxima.apply (lim : G.Maxima A w D B S f) (g : G.Fits D)
    (h : Feasible A w D B S) (small : ∀ i ∈ G.pick S, u i ≤ f i) :
    G.Legal D (G.width S u) ∧ Feasible A w (G.move D (G.width S u)) B S := by
  have ok (k : Fin v) : G.Room A w D B S k (G.width S u k) := by
    unfold width
    split
    · rename_i hk; exact (lim k hk).room.mono (small k hk)
    · exact zero_room h _ _
  have le := g.legal (G.share S u) (fun k => (ok k).1)
  exact ⟨le,(move_iff g le h).mpr (fun k => (ok k).2)⟩

theorem Maxima.hit (lim : G.Maxima A w D B S f)
    (_le : G.Legal D (G.width S u)) (hk : k ∈ G.pick S) (eq : u k = f k) :
    let D' := G.move D (G.width S u)
    (∃ i ∈ G.star k, D'.len i = 0) ∨
      ∃ J T, G.Local A B S k J T ∧ Tight A w D' B S J T := by
  have val : G.width S u k = f k := by simp [width,hk,eq]
  rcases (lim k hk).event with ⟨i,hi,t⟩|⟨J,T,l,s⟩
  · have lo := G.toll_le (G.width S u) k i
    rw [toll,ite_eq_left hi,val] at lo
    exact Or.inl ⟨i,hi,Nat.sub_eq_zero_of_le (t.le.trans lo)⟩
  · exact Or.inr ⟨J,T,l,l.tie (by rw [val,s])⟩

variable {X : Snapshot r p e}

def moved (G : Locations r e v) (X : Snapshot r p e) (u : Fin v → ℕ) :=
  {X with dual := G.move X.dual (G.width X.live u)}

theorem common_action (h : X.valid A c) (g : G.Fits X.dual)
    (red : (G.nodes X.live).Reduced X.live.card)
    (lim : G.Maxima A (markedCost c X.marks) X.dual X.chosen X.live f)
    (ord : ¬ (G.nodes X.live).special X.live.card)
    (small : ∀ i ∈ G.pick X.live, d ≤ f i) :
    Snapshot.Action A c X (G.moved X (fun _ => d))
      ⟨G.profit X.live (fun _ => d),X.live.card*d,0,0,0⟩ := by
  obtain ⟨le,valid⟩ := lim.apply (u := fun _ => d) g h small
  refine Snapshot.Action.move d _ valid rfl rfl rfl le_rfl ?_ (gains red le) (common_gain red ord d)
  intro i _
  dsimp only [moved,move,width]
  split <;> omega

end NR53.Locations
