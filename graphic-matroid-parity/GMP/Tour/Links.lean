import GMP.Tour.CutOrder

/-!
# Constant-time access to the next compressed piece
-/

namespace GMP.Tour.Swaps

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def nextPiece (a : Points) (ids rev : Array ℕ) (L k j : ℕ) :=
  branch (Cost.lt j k)
    (fun _ =>
      Cost.bind (Cost.read ids j 0) fun raw =>
      Cost.bind (key a raw) fun stop =>
      Cost.bind (sibling raw) fun other =>
      Cost.bind (Cost.read rev other 0) fun loc => ret (stop,loc))
    (fun _ => ret (L,0))

def piece (a : Points) (ids rev : Array ℕ) (L k i : ℕ) :=
  Cost.bind (Cost.read ids i 0) fun raw =>
  Cost.bind (key a raw) fun start =>
  Cost.bind (Cost.add i 1) fun j =>
  Cost.bind (nextPiece a ids rev L k j) fun z =>
  Cost.bind (Cost.sub z.1 start) fun length =>
  ret (start,length,z.2)

abbrev Args := Points × Array ℕ × Array ℕ × ℕ × ℕ

theorem readPiece {F : Type} [Field F] [DecidableEq F] :
    Reads F (fun z : Args => piece z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  dsimp only [Reads]
  certify_cost

theorem nextPiece_spec (a : Points) (ids rev : Array ℕ) (L i : ℕ) :
    let z := nextPiece a ids rev L (count a) (i+1)
    z.1 = (base a L ids (i+1),jump a ids rev i) ∧ z.2 ≤ 28 := by
  by_cases ok : i+1 < count a
  · obtain ⟨eq,c⟩ := key_eq a (load ids (i+1))
    obtain ⟨sm,d⟩ := sibling_eq (load ids (i+1))
    have rd (a : Array ℕ) (j : ℕ) : Cost.read a j 0 = (load a j,1) := rfl
    simp [nextPiece,branch,Cost.lt,ok,Cost.bind,rd,ret,base,jump,eq,sm]
    omega
  simp [nextPiece,branch,Cost.lt,ok,ret,base,jump]

theorem piece_spec (a : Points) (ids rev : Array ℕ) (L i : ℕ) (hi : i < count a) :
    let z := piece a ids rev L (count a) i
    z.1 = (base a L ids i,base a L ids (i+1)-base a L ids i,jump a ids rev i) ∧ z.2 ≤ 49 := by
  obtain ⟨eq,c⟩ := key_eq a (load ids i)
  obtain ⟨sm,d⟩ := nextPiece_spec a ids rev L i
  have rd : Cost.read ids i 0 = (load ids i,1) := rfl
  have now : cut a (load ids i) = base a L ids i := by rw [base,ite_eq_left hi]
  simp [piece,Cost.bind,rd,ret,Cost.add,Cost.sub,eq,sm,now]
  omega

variable {L : ℕ} {a : Points} {next f g : ℕ → ℕ} {ids rev : Array ℕ}

theorem circuitData (h : Swaps L next a) (r : Ranks L next 0 f g)
    (o : Order.Indexing (key a) (count a) ids)
    (v : Order.Inverse (count a) ids rev) :
    let b := base a L ids
    CircuitData (count a) 0 49 b (fun i => b (i+1)-b i) (jump a ids rev)
      (f ∘ b) (piece a ids rev L (count a)) := by
  have p := h.compression o v
  exact ⟨p.circuit h.tour,p.nonempty,by rw [Function.comp_apply,p.first,r.zero],
    fun _ hi nz => p.shift h.tour r hi nz,fun i hi => (piece_spec a ids rev L i hi).1,
    fun i hi => (piece_spec a ids rev L i hi).2⟩

theorem scan_spec (h : Swaps L next a) (r : Ranks L next 0 f g)
    (o : Order.Indexing (key a) (count a) ids)
    (v : Order.Inverse (count a) ids rev) :
    let z := scan (piece a ids rev L (count a)) (count a) 0
    Samples L f z.1 false ∧ z.1.size = count a ∧
    (∀ x, Present z.1 false x ↔ x = 0 ∨ ∃ y, altered a y ∧ x = y+1) ∧
    z.2 ≤ 4+58*count a := by
  obtain ⟨⟨sz,data⟩,cost⟩ := (h.circuitData r o v).run
  have p := h.compression o v
  let z := scan (piece a ids rev L (count a)) (count a) 0
  have hit (x : ℕ) : Present z.1 false x ↔ ∃ i < count a, base a L ids i = x := by
    constructor
    · rintro ⟨i,hi,eq⟩
      have lt := hi.trans_eq sz
      rw [data i lt] at eq
      exact ⟨i,lt,eq⟩
    rintro ⟨i,hi,eq⟩
    exact ⟨i,hi.trans_eq sz.symm,by rw [data _ hi,eq]⟩
  rw [Nat.mul_comm (count a)] at cost
  refine ⟨⟨(hit _).mpr ⟨0,p.nonempty,p.first⟩,?_,?_,?_⟩,sz,
    fun x => (hit x).trans (cut_iff o),cost⟩
  · intro i hi
    have lt := hi.trans_eq sz
    rw [data i lt]
    exact p.start lt
  · intro i hi
    rw [data i (hi.trans_eq sz)]
    rfl
  exact fun x hx miss => p.smooth h.tour r x hx (fun yes => miss ((hit _).mpr yes))

end GMP.Tour.Swaps
