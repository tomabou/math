import NR53.Commit
import NR53.Fewer
import NR53.Ready

/-! Arbitrary maximizers and the concrete simplifier, in the finite
prefix relation. The implementation need not search through routings. -/
set_option autoImplicit false
namespace NR53.Snapshot
open Finset Locations Forest
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {X Y Z : Snapshot r p e} {b : Counts} {J : Selection p} {T : Selection r}
  {G : Locations r e v} {E : Prices r e} {ρ : Fin e → Fin e}

def settled (X : Snapshot r p e) (J : Selection p) (T : Selection r)
    (D : Prices r e) : Snapshot r p e :=
  ⟨J,T,X.marks,D,D.live.card+1⟩

theorem Prepared.clear_with (h : Prepared A c Y) (pre : Prefix A c X Y b)
    (best : MaxTie A (markedCost c Y.marks) Y.dual Y.chosen Y.live J T)
    (res : Y.dual.Respects T ρ) (simple : (Y.dual.fold ρ).Simple T) :
    let Z := settled Y J T (Y.dual.fold ρ)
    Ready A c Z ∧ ∃ d, Prefix A c X Z d := by
  let U := {Y with chosen := J,live := T}
  let Z := settled Y J T (Y.dual.fold ρ)
  have valid : Z.valid A c := res.feasible (h.valid.exchange best.1)
  have small := Prices.no_more Y.dual ρ
  have act : Action A c U Z ⟨0,U.live.card * 0,0,0,0⟩ := by
    apply Action.move (X := U) (Y := Z) 0 0 valid rfl rfl rfl ((Nat.add_le_add_right small 1).trans h.enough)
    · intro i _
      change Y.dual.price i - Y.dual.price i ≤ ((0:ℕ):ℤ)
      simp
    · simp [U,Z,settled,Prices.fold_total]
      exact sub_self _
    · simp
  exact ⟨⟨⟨valid,res.coherent (h.coherent.restrict best.1.sub),
    h.nested.folded ρ,le_rfl⟩,rfl,simple,Prices.fold_exhausted ρ best.exhausted⟩,
    _,(pre.more (Action.tie best.1)).more act⟩

theorem Ready.special_with {f : Fin v → ℕ} (h : Ready A c X) (g : G.Fits X.dual)
    (paths : G.Paths X.dual) (red : (G.nodes X.live).Reduced X.live.card)
    (num : X.vertices = v) (lim : G.Maxima A (markedCost c X.marks) X.dual X.chosen X.live f)
    (sp : (G.nodes X.live).special X.live.card)
    (best : MaxTie A (markedCost c X.marks) (G.moved X f).dual X.chosen X.live J T)
    (res : (G.moved X f).dual.Respects T ρ) (simple : ((G.moved X f).dual.fold ρ).Simple T) :
    let Z := settled X J T ((G.moved X f).dual.fold ρ)
    Ready A c Z ∧ Action A c X Z ⟨0,0,0,0,1⟩ ∧ Z.todo < X.todo := by
  let P := (G.moved X f).dual
  let Z := settled X J T (P.fold ρ)
  obtain ⟨le,y⟩ := lim.apply (u := f) g h.valid (fun _ _ => le_rfl)
  have drop (k) (hk : k ∈ G.pick X.live) := omit_one g paths sp lim h.valid best hk
  obtain ⟨τ,w,sm⟩ := prune g (moved_live G X.dual (G.width X.live f)) drop
  have valid : Z.valid A c := res.feasible (y.exchange best.1)
  have eq : X.amount c = Z.amount c := by
    have a := gains red le
    rw [special_zero sp f,Nat.cast_zero] at a
    have b := best.1.exactCost
    change slack _ P _ _ _ _ = 0 at b
    change cost P.price X.live - cost X.dual.price X.live + P.total - X.dual.total = 0 at a
    unfold slack potential at b
    simp only [amount,Z,settled,potential,Prices.fold_total]
    change _ = cost (markedCost c X.marks) J + cost P.price T + P.total
    omega
  have edges := h.exactCount
  have shr : 8*Z.vertices ≤ 7*X.vertices := by
    have z : v ≤ 8*(G.pick X.live).card := (Sites.special_nodes sp).1
    have small : (P.fold ρ).live.card ≤ (P.fold τ).live.card := Prices.fewer res simple w
    change (P.fold τ).live.card + (G.pick X.live).card ≤ X.dual.live.card at sm
    change 8*((P.fold ρ).live.card+1) ≤ _
    omega
  have co := res.coherent ((preserve paths h.coherent le).restrict best.1.sub)
  have s : Z.live.card ≤ X.live.card := card_le_card best.1.sub
  exact ⟨⟨⟨valid,co,(h.nested.moved G (G.width X.live f)).folded ρ,le_rfl⟩,rfl,
    simple,Prices.fold_exhausted ρ best.exhausted⟩,
    Action.shrink valid eq rfl best.1.sub shr (by omega),by change Z.todo < _; unfold todo; omega⟩

/-! A concrete choice of move, maximum tie and coalescing. -/
theorem Ready.advance (h : Ready A c Y) (pre : Prefix A c X Y b)
    (g : G.Fits Y.dual) (paths : G.Paths Y.dual)
    (red : (G.nodes Y.live).Reduced Y.live.card)
    (num : Y.vertices = v)
    (z : Instruction G A (markedCost c Y.marks) Y.dual Y.chosen Y.live E) :
    Feasible A (markedCost c Y.marks) E Y.chosen Y.live ∧
    ∀ J T, MaxTie A (markedCost c Y.marks) E Y.chosen Y.live J T →
      ∀ ρ, E.Respects T ρ → (E.fold ρ).Simple T →
        let Z := settled Y J T (E.fold ρ)
        Ready A c Z ∧ (∃ d, Prefix A c X Z d) ∧ Z.todo < Y.todo := by
  obtain ⟨f,lim,e⟩ := z
  split at e
  next sp =>
    subst E
    refine ⟨(lim.apply (u := f) g h.valid (fun _ _ => le_rfl)).2,?_⟩
    intro J T best ρ res simple
    obtain ⟨z,a,w⟩ := h.special_with g paths red num lim sp best res simple
    exact ⟨z,⟨_,pre.more a⟩,w⟩
  next sp =>
    obtain ⟨k,hk,small,rfl⟩ := e
    let u := G.width Y.live (fun _ => f k)
    let U := G.moved Y (fun _ => f k)
    have act := common_action h.valid g red lim sp small
    obtain ⟨le,valid⟩ := lim.apply (u := fun _ => f k) g h.valid small
    have sub : U.dual.live ⊆ Y.dual.live := moved_live G Y.dual u
    have hv := card_le_card sub
    have ok : Prepared A c U := ⟨valid,preserve paths h.coherent le,h.nested.moved G u,
      (Nat.add_le_add_right hv 1).trans h.enough⟩
    refine ⟨valid,?_⟩
    intro J T best ρ res simple
    obtain ⟨a,t⟩ := ok.clear_with (pre.more act) best res simple
    refine ⟨a,t,?_⟩
    change (U.dual.fold ρ).live.card + 1 + T.card < Y.vertices + Y.live.card
    have s := Prices.no_more U.dual ρ
    have edges := h.exactCount
    have l : T.card ≤ Y.live.card := card_le_card best.1.sub
    rcases lim.hit le hk rfl with ⟨i,hi,zi⟩|⟨K,S,r,z⟩
    · have p : U.dual.live.card < Y.dual.live.card := by
        apply card_lt_card
        refine ⟨sub,fun a => ?_⟩
        have ht := Prices.mem_live.mp (a (Prices.mem_live.mpr (g.positive k i hi)))
        exact ht.ne' zi
      omega
    · have p := best.2 K S z
      have m : S.card < Y.live.card := card_lt_card ⟨r.aug.2.1,by
        intro j
        have e := r.aug.2.2
        rw [sdiff_eq_empty_iff_subset.mpr j,card_empty] at e
        omega⟩
      omega

end NR53.Snapshot
