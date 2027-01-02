import NR15.Root.SiteMotion
import NR15.Root.Initial

/-! The actual high-height choice. At common steps only unit movement
is needed. At sparse steps the selected light balanced sites have
arbitrary possibly different widths. -/
set_option autoImplicit false
namespace NR15.Root.Sites
open NR53 Finset Locations Snapshot
variable {F : Type} [Field F] {r p e v h g : ℕ} {A : Mat F r p}
  {c : Fin p → ℤ} {D E : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {f mass : Fin v → ℕ}
  {ρ : Fin e → Fin e} {X : Snapshot r p e} {a : Counts} {l m : List ℕ}
  {ds : List (Selection p)}

def account (G : Locations r e v) (S : Selection r) (mass : Fin v → ℕ) (h : ℕ)
    (B J : Selection p) : Counts :=
  ⟨gain G S mass h,S.card,(J \ B).card,(B \ J).card,0⟩

theorem common_step (past : Cost.High A c X (reduced B S D) a l)
    (big : Real.sqrt (r:ℝ) ≤ S.card)
    (b : Clean A c D B S) (ok : G.Fits D) (paths : G.Paths D)
    (ord : common (G.nodes S) S.card)
    (mov : E = G.move D (width G S mass h (fun _ => 1)))
    (z : Rounds A c E B S 1 J T m ds)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Cost.High A c X (reduced J T (E.fold ρ)) (a.append (account G S mass h B J)) (l++m) ∧
      Clean A c (E.fold ρ) J T ∧
      (account G S mass h B J).added + (account G S mass h B J).removed = lengths ds := by
  obtain ⟨le,y⟩ := ordinary_safe ok b.ready.coherent b.ready.valid b.ready.exhausted mass h
  have valid : Feasible A (markedCost c B) E B S := mov.symm ▸ y
  have w := z.settled valid
  have co : Coherent E S := mov.symm ▸ preserve paths b.ready.coherent le
  have ne : E.Nested := mov.symm ▸ b.ready.nested.moved G (width G S mass h (fun _ => 1))
  have sub : E.live ⊆ D.live := mov.symm ▸ moved_live G D (width G S mass h (fun _ => 1))
  have sm := Nat.add_le_add_right (card_le_card sub) 1
  have step : Action A c (reduced B S D) (atBasis B S E (D.live.card+1))
      ⟨gain G S mass h,S.card*1,0,0,0⟩ := by
    rw [mov]
    refine Action.move 1 _ y rfl rfl rfl le_rfl ?_ (rise_ordinary ord le) ?_
    · intro i _
      dsimp only [reduced,atBasis,Locations.move,width]
      split <;> omega
    · simpa only [reduced,atBasis,mul_one,gain,picked] using (ordinary ord mass h).1
  have start := Prefix.more (Prefix.start b.ready.valid) step
  have pre := Cost.prefix_append start (w.cut.commit valid _)
  have post := pre.more (clean_up (w.cut.feasible valid) _ sm res)
  refine ⟨.step past ?_ big le_rfl w.caps,w.cut.fold valid co ne w.closed res simple,
    (z.commit valid 0).2.1⟩
  simpa only [reduced,Counts.append,Counts.zero,account,markBill,zero_add,add_zero,mul_one] using post

theorem sparse_step (past : Cost.High A c X (reduced B S D) a l)
    (b : Clean A c D B S) (ok : G.Fits D) (paths : G.Paths D)
    (red : (G.nodes S).Reduced S.card) (num : D.live.card+1 = v)
    (ord : ¬common (G.nodes S) S.card) (small : 32*(∑ i, mass i) ≤ S.card*h)
    (lim : ∀ k ∈ picked G S mass h, G.Critical A (markedCost c B) D B S k (f k))
    (mov : E = G.move D (width G S mass h f))
    (z : Capped A (markedCost c B) E B S J T r g)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Cost.High A c X (reduced J T (E.fold ρ)) (a.append (shrinkBill B J)) (l++[r]) ∧
      Clean A c (E.fold ρ) J T ∧
      8*(reduced J T (E.fold ρ)).vertices ≤ 7*(reduced B S D).vertices := by
  obtain ⟨le,y⟩ := safe ok b.ready.valid (fun k hk => (lim k hk).room)
  have valid : Feasible A (markedCost c B) E B S := mov.symm ▸ y
  have done := z.all valid (by omega)
  have drop (k) (hk : k ∈ picked G S mass h) : ∃ i j, G.Omit E T k i j := by
    rw [mov] at done z ⊢
    exact omit_light ok paths red ord small (lim k hk) y b.no z.tie done hk
  have sub : E.live ⊆ D.live := mov.symm ▸ moved_live G D (width G S mass h f)
  have mono (i) (hi : i ∈ picked G S mass h) (j) (hj : j ∈ picked G S mass h) :
      G.color i = G.color j :=
    color (x := G.nodes S) (t := S.card) (mass := mass) (h := h) hi hj
  obtain ⟨τ,w,sm⟩ := Locations.prune_group ok mono sub drop
  have old := res.feasible (valid.exchange z.tie)
  let W : Snapshot r p e := ⟨J,T,B,E.fold ρ,(E.fold ρ).live.card+1⟩
  have eq : (reduced B S D).amount c = W.amount c := by
    have u := rise_special red ord small le
    dsimp only at u
    rw [← mov] at u
    have d := z.tie.exactCost
    unfold slack potential at d
    simp only [amount,reduced,atBasis,W,potential,Prices.fold_total]
    change _ = cost (markedCost c B) J + cost E.price T + E.total
    omega
  have shr : 8*((E.fold ρ).live.card+1) ≤ 7*(D.live.card+1) := by
    have u : v ≤ 8*(picked G S mass h).card := (special red ord small).1
    have : (E.fold ρ).live.card ≤ (E.fold τ).live.card := Prices.fewer res simple w
    omega
  have co : Coherent E S := mov.symm ▸ preserve paths b.ready.coherent le
  have ne : E.Nested := mov.symm ▸ b.ready.nested.moved G (width G S mass h f)
  have act : Action A c (reduced B S D) W ⟨0,0,0,0,1⟩ :=
    .shrink old eq rfl z.tie.sub shr (Nat.succ_pos _)
  have pre := Prefix.more (Prefix.start b.ready.valid) act
  have path := pre.more (watch old ((E.fold ρ).live.card+1))
  refine ⟨.shrink past ?_ (Nat.zero_lt_succ 0),z.toCut.fold valid co ne done res simple,shr⟩
  simpa only [reduced,Counts.append,Counts.zero,markBill,shrinkBill,zero_add,add_zero] using path

end NR15.Root.Sites
