import GMP.Tour.Input
import GMP.Tour.Cuts
import GMP.Tour.Transition

/-!
# Initial ranks and comparisons on the flat input

The graph and the canonical chart are read-only. The new array contains
the rank of each permanent token, indexed by that token's name. The
choice of local rotations is retained as a logical witness, so it need
not be stored with the rank tables.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

def room (n m : ℕ) := (n+1)+2*(2*m+n)

def shape (d : GMP.Input) :=
  Cost.bind (size d.2) fun four =>
  Cost.bind (Cost.add d.1 1) fun V =>
  Cost.bind (Cost.mul 2 d.1) fun twice =>
  Cost.bind (Cost.add four twice) fun ends =>
  Cost.bind (Cost.add V ends) fun L =>
  ret (four,V,L)

def setup (d : GMP.Input) (a : Array Tree.Row) :=
  Cost.bind (shape d) fun s =>
  initial (readHome d s.1 s.2.1) (readPartner a s.2.1) s.2.1 s.2.2 d.1

theorem checkedSetup {E F : Type} [Field F] [DecidableEq F]
    {d : E → GMP.Input} {a : E → Array Tree.Row} (hd : View F d) (ha : View F a) :
    Checked F (fun z => keep z (setup (d z) (a z))) := by
  have form : Expr F shape := by certify_cost
  unfold setup
  apply letKeep
  · exact .input hd form
  let X := E × ℕ × ℕ × ℕ
  have graph : View F (fun z : X => d z.1) := .comp (.fst .arg) hd
  have vertices : View F (fun z : X => z.2.2.1) := .fst (.snd (.snd .arg))
  have hh := readsHome.focus (.pair graph (.pair (.fst (.snd .arg)) vertices))
  have hm := readsPartner.focus (.pair (.comp (.fst .arg) ha) vertices)
  have work := checkedInitial hh hm vertices (.snd (.snd (.snd .arg))) (.fst graph)
  exact checkedKeepMove work .fst

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {onTree : ℕ → Bool} {rot rank : ℕ → ℕ}

structure Realizes (G : Instance (Fin n) (Fin m)) (onTree : ℕ → Bool)
    (rot rank : ℕ → ℕ) : Prop where
  tree : Spanning (n+1) (2*m+n) (home G) onTree
  rotation : Rotation (n+1) (room n m) (home G) rot
  ordered : Ordered (room n m) n (rot ∘ partner (n+1) onTree) rank

theorem room_eq (n m : ℕ) : room n m = 3*n+4*m+1 := by unfold room; omega

theorem shape_eq (G : Instance (Fin n) (Fin m)) :
    shape (GMP.encode G) = ((4*m,n+1,room n m),10) := by
  simp only [shape,Cost.bind,size,encode_size,Cost.add,Cost.mul,ret]
  change ((4*m,n+1,n+1+(4*m+2*n)),10) = _
  rw [show n+1+(4*m+2*n) = room n m by rw [room_eq]; omega]

theorem setup_spec (chart : Tree.Chart G s a) :
    let z := setup (GMP.encode G) a
    z.1.size = room n m ∧
      (∃ rot, Realizes G (chartOn a) rot (rankAt z.1)) ∧ z.2 ≤ 100+174*n+232*m := by
  have tree := (embedded chart).spanning
  have len : n+1 ≤ room n m := Nat.le_add_right _ _
  have lt : n < room n m := (Nat.lt_succ_self _).trans_le len
  obtain ⟨sz,⟨r,h,o⟩,cost⟩ := initial_spec tree.wiring len tree.vertices tree.fit lt
    (fun x _ => (readHome_spec (GMP.encode G) (4*m) (n+1) x).1)
    (fun x _ => (readHome_spec (GMP.encode G) (4*m) (n+1) x).2)
    (fun x _ => (readPartner_spec a (n+1) x).1)
    (fun x _ => (readPartner_spec a (n+1) x).2)
  simp only [setup,Cost.bind,shape_eq]
  refine ⟨sz,⟨r,tree,h,o⟩,?_⟩
  change 10+(initial (readHome (GMP.encode G) (4*m) (n+1))
    (readPartner a (n+1)) (n+1) (room n m) n).2+1 ≤ _
  have mass := room_eq n m
  change (initial (readHome (GMP.encode G) (4*m) (n+1))
    (readPartner a (n+1)) (n+1) (room n m) n).2 ≤ 15+16+room n m*(13+16+29) at cost
  omega

theorem Realizes.coordinate (h : Realizes G onTree rot rank) {e : ℕ}
    (he : e < 2*m+n) (live : onTree e = true) {S : ℕ → Prop}
    (cut : Cut (n+1) (2*m+n) (home G) onTree e S)
    {u v : ℕ} (hu : u < room n m) (hv : v < room n m) :
    coord rank (arc (n+1) e false) (arc (n+1) e true) u v ≠ 0 ↔
      ¬ (S (home G u) ↔ S (home G v)) := by
  have lt := arc_lt (n+1) he false
  have ne : partner (n+1) onTree (arc (n+1) e false) ≠ arc (n+1) e false := by
    simp [partner_active live,arc_inj]
  have test := h.tree.wiring.coordinate h.rotation h.ordered lt ne (cut.tokens live false) hu hv
  rw [partner_active live] at test
  exact test

end GMP.Tour
