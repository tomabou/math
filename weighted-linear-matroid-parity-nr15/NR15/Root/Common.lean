import NR15.Root.Special

/-! Numerical common movement, then a doubling visit and a fold.
The numerical prefix pays for exactly the observed supports, even
though the disjoint commitments may be combined into one tie. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset Locations Snapshot
open scoped symmDiff

variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {c : Fin p → ℤ} {D E : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {f : Fin v → ℕ} {k : Fin v}
  {ρ : Fin e → Fin e} {X : Snapshot r p e} {a : Counts} {l m : List ℕ}
  {ds : List (Selection p)}

def bill (G : Locations r e v) (S : Selection r) (B J : Selection p) (δ : ℕ) : Counts :=
  ⟨G.profit S (fun _ => δ),S.card*δ,(J \ B).card,(B \ J).card,0⟩

theorem clean_up (h : Feasible A (markedCost c J) E J T) (n : ℕ)
    (sm : E.live.card+1 ≤ n) (res : E.Respects T ρ) :
    Action A c (atBasis J T E n) (reduced J T (E.fold ρ)) Counts.zero := by
  have l := (Nat.add_le_add_right (Prices.no_more E ρ) 1).trans sm
  have u : Action A c (atBasis J T E n) (reduced J T (E.fold ρ))
      ⟨0,T.card*0,0,0,0⟩ := by
    apply Action.move (X := atBasis J T E n) (Y := reduced J T (E.fold ρ)) 0 0 (res.feasible h) rfl rfl rfl l
    · intro i _
      change E.price i - E.price i ≤ ((0:ℕ):ℤ)
      simp
    · simp [reduced,atBasis,Prices.fold_total]
      exact sub_self _
    simp
  simpa [Counts.zero] using u

theorem common (h : Clean A c D B S) (ok : G.Fits D) (paths : G.Paths D)
    (red : (G.nodes S).Reduced S.card)
    (lim : G.Maxima A (markedCost c B) D B S f)
    (ord : ¬ (G.nodes S).special S.card)
    (hk : k ∈ G.pick S) (small : ∀ i ∈ G.pick S, f k ≤ f i)
    (move : E = G.move D (G.width S (fun _ => f k)))
    (a : Rounds A c E B S 1 J T m ds)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Clean A c (E.fold ρ) J T ∧
    Prefix A c (reduced B S D) (reduced J T (E.fold ρ)) (bill G S B J (f k)) ∧
    (reduced J T (E.fold ρ)).todo < (reduced B S D).todo ∧
    S.card ≤ (bill G S B J (f k)).area ∧ Cost.Doubles 1 m (S.card - T.card) ∧
    (bill G S B J (f k)).added + (bill G S B J (f k)).removed = lengths ds := by
  obtain ⟨le,y⟩ := lim.apply (u := fun _ => f k) ok h.ready.valid small
  have valid : Feasible A (markedCost c B) E B S := move.symm ▸ y
  have w := a.settled valid
  have co : Coherent E S := move.symm ▸ preserve paths h.ready.coherent le
  have ne : E.Nested := move.symm ▸ h.ready.nested.moved G (G.width S (fun _ => f k))
  have sub : E.live ⊆ D.live := move.symm ▸ moved_live G D (G.width S (fun _ => f k))
  have sm := Nat.add_le_add_right (card_le_card sub) 1
  have step : Action A c (reduced B S D) (atBasis B S E (D.live.card+1))
      ⟨G.profit S (fun _ => f k),S.card*f k,0,0,0⟩ := by
    rw [move]
    exact common_action h.ready.valid ok red lim ord small
  have start := Prefix.more (Prefix.start h.ready.valid) step
  have pre := Cost.prefix_append start (w.cut.commit valid _)
  have post := pre.more (clean_up (w.cut.feasible valid) _ sm res)
  refine ⟨w.cut.fold valid co ne w.closed res simple,?_,?_,?_,w.caps,(a.commit valid 0).2.1⟩
  · simpa only [reduced,Counts.append,Counts.zero,bill,markBill,zero_add,add_zero] using post
  · change (E.fold ρ).live.card+1+T.card < D.live.card+1+S.card
    have z := Prices.no_more E ρ
    have t := card_le_card w.cut.tie.sub
    have event := lim.hit le hk rfl
    dsimp only at event
    rw [← move] at event
    rcases event with ⟨i,hi,zi⟩ | ⟨K,U,o,hit⟩
    · have p : E.live.card < D.live.card := by
        apply card_lt_card
        refine ⟨sub,fun a => ?_⟩
        exact (Prices.mem_live.mp (a (Prices.mem_live.mpr (ok.positive k i hi)))).ne' zi
      omega
    · have p : T ≠ S := by
        intro e
        subst T
        have u := (h.no.reprice E) J w.cut.tie
        have incl : B ∆ J ⊆ B ∆ K := by rw [u]; simp
        have q := w.closed _ _ hit hit.sub incl
        have b := o.aug.2.2
        simp [q] at b
      have p' := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨w.cut.tie.sub,p⟩)
      omega
  · exact Nat.le_mul_of_pos_right S.card (lim k hk).pos

theorem high_common (past : Cost.High A c X (reduced B S D) a l)
    (big : Real.sqrt (r:ℝ) ≤ S.card)
    (h : Clean A c D B S) (ok : G.Fits D) (paths : G.Paths D)
    (red : (G.nodes S).Reduced S.card)
    (lim : G.Maxima A (markedCost c B) D B S f)
    (ord : ¬ (G.nodes S).special S.card)
    (hk : k ∈ G.pick S) (small : ∀ i ∈ G.pick S, f k ≤ f i)
    (move : E = G.move D (G.width S (fun _ => f k)))
    (z : Rounds A c E B S 1 J T m ds)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Cost.High A c X (reduced J T (E.fold ρ)) (a.append (bill G S B J (f k))) (l++m) ∧
      Clean A c (E.fold ρ) J T ∧
      (reduced J T (E.fold ρ)).todo < (reduced B S D).todo := by
  obtain ⟨u,p,t,paid,caps,_⟩ := common h ok paths red lim ord hk small move z res simple
  exact ⟨.step past p big paid caps,u,t⟩

end NR15.Root
