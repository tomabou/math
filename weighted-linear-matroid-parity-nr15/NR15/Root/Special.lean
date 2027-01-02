import NR15.Root.Prune
import NR15.Root.Rounds
import NR53.Fewer
import NR53.Ready

/-! Issue the exceptional motion before observing the flipped real
pairs. The exact same prefix carries the shrink and observation bills. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset Locations Snapshot
open scoped symmDiff

variable {F : Type} [Field F] {r p e v n : ℕ} {A : Mat F r p}
  {c : Fin p → ℤ} {D E : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {f : Fin v → ℕ} {g : ℕ}
  {ρ : Fin e → Fin e} {X : Snapshot r p e} {a : Counts} {l : List ℕ}

structure Clean (A : Mat F r p) (c : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (S : Selection r) : Prop where
  ready : Ready A c (atBasis B S D (D.live.card+1))
  no : NoNeutral A (markedCost c B) D B S

def reduced (B : Selection p) (S : Selection r) (D : Prices r e) :=
  atBasis B S D (D.live.card+1)

theorem Cut.fold (h : Feasible A (markedCost c B) E B S)
    (co : Coherent E S) (ne : E.Nested)
    (z : Cut A (markedCost c B) E B S J T)
    (done : Closed A (markedCost c B) E B S J T)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Clean A c (E.fold ρ) J T :=
  ⟨⟨⟨res.feasible (z.feasible h),res.coherent (co.restrict z.tie.sub),
      ne.folded ρ,le_rfl⟩,rfl,simple,Prices.fold_exhausted ρ ((z.exhausted h).mp done)⟩,
    (z.noNeutral h).reprice _⟩

def shrinkBill (B J : Selection p) : Counts :=
  ⟨0,0,(J \ B).card,(B \ J).card,1⟩

theorem special (h : Clean A c D B S) (ok : G.Fits D) (paths : G.Paths D)
    (red : (G.nodes S).Reduced S.card) (num : D.live.card+1 = v)
    (lim : G.Maxima A (markedCost c B) D B S f)
    (sp : (G.nodes S).special S.card)
    (move : E = G.move D (G.width S f))
    (z : Capped A (markedCost c B) E B S J T r g)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Clean A c (E.fold ρ) J T ∧
    Prefix A c (reduced B S D) (reduced J T (E.fold ρ)) (shrinkBill B J) ∧
    8*(reduced J T (E.fold ρ)).vertices ≤ 7*(reduced B S D).vertices ∧
    (reduced J T (E.fold ρ)).todo < (reduced B S D).todo := by
  obtain ⟨le,y⟩ := lim.apply (u := f) ok h.ready.valid (fun _ _ => le_rfl)
  have valid : Feasible A (markedCost c B) E B S := move.symm ▸ y
  have done := z.all valid (by omega)
  have drop (k) (hk : k ∈ G.pick S) : ∃ i j, G.Omit E T k i j := by
    rw [move] at done z ⊢
    exact NR15.Root.omit_one ok paths sp lim h.ready.valid h.no z.tie done hk
  have small : E.live ⊆ D.live := move.symm ▸ moved_live G D (G.width S f)
  obtain ⟨τ,w,sm⟩ := Locations.prune ok small drop
  have old := res.feasible (valid.exchange z.tie)
  let W : Snapshot r p e := ⟨J,T,B,E.fold ρ,(E.fold ρ).live.card+1⟩
  have eq : (reduced B S D).amount c = W.amount c := by
    have u := gains red le
    rw [special_zero sp f,Nat.cast_zero,← move] at u
    have b := z.tie.exactCost
    unfold slack potential at b
    simp only [amount,reduced,atBasis,W,potential,Prices.fold_total]
    change _ = cost (markedCost c B) J + cost E.price T + E.total
    omega
  have shr : 8*((E.fold ρ).live.card+1) ≤ 7*(D.live.card+1) := by
    have u : v ≤ 8*(G.pick S).card := (Sites.special_nodes sp).1
    have : (E.fold ρ).live.card ≤ (E.fold τ).live.card := Prices.fewer res simple w
    omega
  have co : Coherent E S := move.symm ▸ preserve paths h.ready.coherent le
  have ne : E.Nested := move.symm ▸ h.ready.nested.moved G (G.width S f)
  have act : Action A c (reduced B S D) W ⟨0,0,0,0,1⟩ :=
    .shrink old eq rfl z.tie.sub shr (Nat.succ_pos _)
  have pre := Prefix.more (Prefix.start h.ready.valid) act
  have path := pre.more (watch old ((E.fold ρ).live.card+1))
  refine ⟨z.toCut.fold valid co ne done res simple,?_,shr,?_⟩
  · simpa only [reduced,Counts.append,Counts.zero,markBill,shrinkBill,zero_add,add_zero] using path
  change (E.fold ρ).live.card + 1 + T.card < D.live.card + 1 + S.card
  have := card_le_card z.tie.sub
  omega

theorem high_special (past : Cost.High A c X (reduced B S D) a l)
    (h : Clean A c D B S) (ok : G.Fits D) (paths : G.Paths D)
    (red : (G.nodes S).Reduced S.card) (num : D.live.card+1 = v)
    (lim : G.Maxima A (markedCost c B) D B S f)
    (sp : (G.nodes S).special S.card)
    (move : E = G.move D (G.width S f))
    (z : Capped A (markedCost c B) E B S J T r g)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Cost.High A c X (reduced J T (E.fold ρ)) (a.append (shrinkBill B J)) (l++[r]) ∧
      Clean A c (E.fold ρ) J T ∧
      (reduced J T (E.fold ρ)).todo < (reduced B S D).todo := by
  obtain ⟨u,p,_,q⟩ := special h ok paths red num lim sp move z res simple
  exact ⟨.shrink past p (Nat.zero_lt_succ 0),u,q⟩

end NR15.Root
