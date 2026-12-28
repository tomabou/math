import GMP.Panels.ForcedVisible

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)

def Mated (r w : Row n m) : Prop :=
  ∀ J i, B.height J < i → (h.High J i r → h.Low J i w) ∧ (h.High J i w → h.Low J i r)

theorem central_mated (top : h.central r w) : B.Mated r w := by
  have desc := Scene.centre_descending top
  obtain ⟨_,_,l,u,d,a,b⟩ := h.central_left top
  intro J i _
  refine ⟨fun high => (high.2.2 desc).elim,?_⟩
  rintro ⟨⟨e,read,g⟩,rank,_⟩
  have eq := Sum.inr.inj (Option.some.inj (b.symm.trans read))
  exact ⟨⟨d,a,(congrArg Draft.group eq).trans g⟩,l.trans (u.symm.trans rank),desc⟩

variable {ε : Bool} {r' w' : Row n m}

theorem child_left (old : B.Mated r w)
    (minor : UMP.Root.Cross ((B.view ε).virtual.A r) ((B.view ε).virtual.A w) r' w')
    (gap : B.height J < i) (hit : h.High J i r') : h.Low J i w' := by
  have next := gap.trans (Nat.lt_succ_self i)
  by_cases diag : (B.view ε).virtual.A r r' * (B.view ε).virtual.A w w' = 0
  · unfold UMP.Root.Cross at minor
    rw [diag] at minor
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp (Ne.symm minor)
    exact B.low_down gap ((old J (i+1) next).2 (B.high_up gap hit y)) x
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp diag
  exact B.low_down gap ((old J (i+1) next).1 (B.high_up gap hit x)) y

theorem mated (reach : (B.view ε).virtual.Reach r w) : B.Mated r w := by
  induction reach with
  | root t =>
    rcases t with c | ⟨l,r,_⟩
    · exact B.central_mated c
    intro J i _
    constructor
    · rintro ⟨⟨d,atD,g⟩,_,hi⟩
      exact (hi (l.2 d atD J g)).elim
    rintro ⟨⟨d,atD,g⟩,_,hi⟩
    exact (hi (r.2 d atD J g)).elim
  | down _ minor ih =>
    exact fun _ _ gap =>
      ⟨B.child_left ih minor gap,B.child_left ih minor.flip gap⟩

theorem guards (ε : Bool) : Board.Guards (B.view ε).virtual (B.view ε).initial := by
  constructor
  · rintro r w ⟨J,i,_,high,_⟩
    left
    intro z e
    apply Eq.symm
    exact h.singleton_of (r := r) (w := z) e.symm (fun a => high.2.2 ((h.tied_iff _).mp a).2)
  rintro r w ⟨J,i,gap,high,low⟩ a b reach
  obtain ⟨l,u⟩ := B.mated reach J i gap
  exact ⟨fun e => h.low_tint (l (e.symm ▸ high)) low,
    fun e => h.low_tint (u (e.symm ▸ high)) low⟩

theorem accurate (ε : Bool) : Board.Accurate (B.view ε).virtual (B.view ε).initial :=
  (B.view ε).accurate (B.guards ε)

end Bag
end GMP.Panels.FrozenChart

