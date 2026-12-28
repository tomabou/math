import GMP.Tour.Setup

/-!
# Generating the two token names of every changed edge

The list contains one-based physical edge identifiers, including any
changed completion edges. Its order is arbitrary. Only the symmetric
difference of the old and new bases is supplied.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def edited (ids : Array ℕ) (i : ℕ) := load ids i - 1

structure Edits (E : ℕ) (old fresh : ℕ → Bool) (ids : Array ℕ) : Prop where
  valid : ∀ i < ids.size, 0 < load ids i ∧ load ids i ≤ E
  unique : ∀ i < ids.size, ∀ j < ids.size, load ids i = load ids j → i = j
  flips : ∀ e < E, old e ≠ fresh e ↔ ∃ i < ids.size, load ids i = e+1

def name (V : ℕ) (ids : Array ℕ) (i : ℕ) :=
  Cost.bind (Cost.read ids i 0) fun k =>
  Cost.bind (Cost.sub k 1) fun e =>
  Cost.bind (Cost.mul 2 e) fun z =>
  Cost.bind (Cost.add V z) fun left =>
  Cost.bind (Cost.add left 1) fun right =>
  ret (left,right)

def names (V : ℕ) (ids : Array ℕ) :=
  Cost.bind (size ids) fun n => fill (0,0) n (name V ids)

theorem checkedNames {X F : Type} [Field F] [DecidableEq F] {V : X → ℕ}
    {ids : X → Array ℕ} (hv : View F V) (hi : View F ids) :
    Checked F (fun z => keep z (names (V z) (ids z))) := by
  have expr : Reads F (fun z : ℕ × Array ℕ => name z.1 z.2) := by
    dsimp only [Reads]
    certify_cost
  unfold names
  apply letKeep
  · exact .size hi
  have work := checkedFill (E := X × ℕ) (.snd .arg) (.lit (.pair .index .index) (0,0))
    (expr.focus (.comp (.fst .arg) (.pair hv hi)))
  exact checkedKeepMove work .fst

structure Named (V : ℕ) (ids : Array ℕ) (a : Points) : Prop where
  size : a.size = ids.size
  idsAt : ∀ i < ids.size, ∀ b : Bool, leg a (2*i+b.toNat) = arc V (edited ids i) b

theorem names_spec (V : ℕ) (ids : Array ℕ) :
    Named V ids (names V ids).1 ∧ (names V ids).2 ≤ 5+17*ids.size := by
  have data (i : ℕ) : name V ids i =
      ((arc V (edited ids i) false,arc V (edited ids i) true),10) := rfl
  obtain ⟨sz,item,c⟩ := fill_spec (n := ids.size) (0,0)
    (g := name V ids) (c := 10) (fun i _ => by rw [data])
  refine ⟨⟨sz,?_⟩,?_⟩
  · intro i hi b
    have eq : point (names V ids).1 false i =
        (arc V (edited ids i) false,arc V (edited ids i) true) := by
      simp only [names,Cost.bind,size,point,item _ hi,data]
      rfl
    cases b
    · rw [Bool.toNat_false,Nat.add_zero,leg_left,eq]
    rw [Bool.toNat_true,leg_right,eq]
  simp only [names,Cost.bind,size]
  omega

variable {V E i j e : ℕ} {ids : Array ℕ} {a : Points} {old fresh : ℕ → Bool}

theorem Edits.bound (h : Edits E old fresh ids) (hi : i < ids.size) : edited ids i < E := by
  have := h.valid _ hi
  unfold edited
  omega

theorem Edits.change (h : Edits E old fresh ids) (hi : i < ids.size) :
    old (edited ids i) ≠ fresh (edited ids i) := by
  have := h.valid _ hi
  exact (h.flips _ (h.bound hi)).mpr ⟨i,hi,by unfold edited; omega⟩

theorem Edits.distinct (h : Edits E old fresh ids) (hi : i < ids.size) (hj : j < ids.size)
    (eq : edited ids i = edited ids j) : i = j := by
  have := h.valid _ hi
  have := h.valid _ hj
  exact h.unique _ hi _ hj (by unfold edited at eq; omega)

theorem Named.represent (h : Named V ids a) (hi : i < 2*a.size) :
    ∃ j < ids.size, ∃ b : Bool, i = 2*j+b.toNat := by
  rw [h.size] at hi
  refine ⟨i/2,by omega,?_⟩
  rcases show i%2 = 0 ∨ i%2 = 1 by omega with even|odd
  · exact ⟨false,by simp; omega⟩
  exact ⟨true,by simp; omega⟩

theorem Named.both (h : Named V ids a) (ed : Edits E old fresh ids)
    (he : e < E) (ne : old e ≠ fresh e) (b : Bool) : altered a (arc V e b) := by
  obtain ⟨i,hi,eq⟩ := (ed.flips _ he).mp ne
  refine ⟨2*i+b.toNat,?_,?_⟩
  · rw [h.size]
    cases b <;> simp <;> omega
  rw [h.idsAt _ hi,edited,eq,Nat.add_sub_cancel]

theorem twin_at (i : ℕ) (b : Bool) :
    twin (2*i+b.toNat) = 2*i+(!b).toNat := by
  cases b <;> simp [twin]

theorem partner_changed (ne : old e ≠ fresh e) (V : ℕ) (b : Bool) :
    partner V fresh (arc V e b) = partner V old (arc V e (!b)) := by
  cases ho : old e <;> cases hf : fresh e <;> simp_all [partner_arc]

theorem Named.changes {home rot : ℕ → ℕ} {marker : ℕ} (h : Named V ids a)
    (ed : Edits E old fresh ids) (tree : Spanning V E home fresh)
    (r : Rotation V (V+2*E) home rot) (m : marker < V) :
    Changes (V+2*E) marker (rot ∘ partner V old) (rot ∘ partner V fresh) a := by
  refine ⟨tree.wiring.circuit r,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,b,rfl⟩ := h.represent hi
    rw [h.idsAt j hj]
    exact ⟨arc_lt V (ed.bound hj) b,ne_of_gt (m.trans_le (arc_le _ _ _))⟩
  · intro i hi j hj eq
    obtain ⟨u,hu,b,rfl⟩ := h.represent hi
    obtain ⟨v,hv,d,rfl⟩ := h.represent hj
    rw [h.idsAt _ hu,h.idsAt _ hv,arc_inj] at eq
    rw [ed.distinct hu hv eq.1,eq.2]
  · intro i hi
    obtain ⟨j,hj,b,rfl⟩ := h.represent hi
    rw [twin_at,h.idsAt _ hj,h.idsAt _ hj,Function.comp_apply,partner_changed (ed.change hj)]
    rfl
  intro t ht fixed
  rcases token_cases ht with lt|⟨e,he,b,rfl⟩
  · simp only [Function.comp_apply,partner_vertex _ lt]
  have same : old e = fresh e := by
    by_contra ne
    exact fixed (h.both ed he ne b)
  simp only [Function.comp_apply,partner_arc,same]

end GMP.Tour
