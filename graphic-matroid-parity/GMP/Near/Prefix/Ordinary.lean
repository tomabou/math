import GMP.Near.Prefix.Adapter

/-!
# Ordinary lists in two layers

The inner table serves all bins and survives numerical-state
changes. An outer table contains lists of selected bins indexed
by copy and vertex. It can be discarded independently of all
inner cursors. The same checked code handles rows in bins and
bin references in outer lists.
-/

namespace GMP.Near.Prefix

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Inner (E : Type) := E × Table
abbrev Ordinary (E : Type) := (Links × Inner E) × Table

variable {E : Type}

def mount (v : E × Directory) := keep v.1 (install v.2)

theorem checkedMount : Checked Bit (mount (E := E)) :=
  .frame (.output checkedInstall .snd)

theorem mount_spec {W : World E} {e : E} {d : Directory} (ok : W.valid e)
    (s : Listed W d) (A : ℕ) :
    let z := mount (e,d)
    (W.layer d A).valid z.1 ∧ z.2+(W.layer d A).bank z.1 ≤
      W.bank e + (5+9*d.size+2*A*mass d) := by
  obtain ⟨sv,pay⟩ := install_spec s A
  exact ⟨⟨ok,sv⟩,by simp only [mount,keep,World.layer]; omega⟩

theorem unmount_spec (W : World E) (d : Directory) (A : ℕ) (s : Inner E)
    (ok : (W.layer d A).valid s) : W.valid s.1 ∧ W.bank s.1 ≤ (W.layer d A).bank s :=
  ⟨ok.1,Nat.le_add_right _ _⟩

def World.ordinary (W : World E) (d : Directory) (r : Links)
    (f : Directory) (A B : ℕ) := ((W.layer d A).indirect r).layer f B

def Palette.ordinary (p : Palette E) := p.layer.indirect.layer

def ordinary (p : Palette E) (a : Reader E) :=
  (atoms p a).layer.indirect.layer

def service (p : Palette E) (a : Reader E) (l : Locator (Ordinary E)) :=
  adapter (ordinary p a) p.ordinary l

variable {W U : World E} {d f : Directory} {r : Links} {p : Palette E}
    {n A B : ℕ} {key : ℕ → ℕ}

theorem Colors.ordinary (h : Colors p W n key) (s : Points (W.layer d A) r) :
    Colors p.ordinary (W.ordinary d r f A B) n key :=
  ((h.layer _ _).indirect s).layer _ _

theorem Advances.ordinary (h : Advances W U) (s : Listed W d) (t : Points (W.layer d A) r)
    (u : Listed ((W.layer d A).indirect r) f) :
    Advances (W.ordinary d r f A B) (U.ordinary d r f A B) :=
  (((h.layer s).indirect t).layer u)

theorem ordinary_bound (p : Palette E) (a : Reader E) :
    ∃ A B C, ∀ (W : World E) d r f n key,
      Singles a W → Colors p W n key → Points (W.layer d A) r →
      Laws (ordinary p a) (W.ordinary d r f A B) C := by
  obtain ⟨R,read⟩ := read_bound a
  obtain ⟨M,N,bin⟩ := bound (atoms p a)
  obtain ⟨J,K,list⟩ := bound (atoms p a).layer.indirect
  let A := rate M N (R+1)
  let B := rate J K (2*A+12+2)
  refine ⟨A,B,2*B+12,?_⟩
  intro W d r f n key single colors links
  have low := (atom_laws single colors read).layer bin d
  exact (low.indirect links).layer list f

theorem service_bound (p : Palette E) (a : Reader E) (l : Locator (Ordinary E)) :
    ∃ A B C, ∀ (W : World E) d r f (U : Union.World (Ordinary E)),
      Singles a W → Colors p W U.references U.key → Points (W.layer d A) r →
      Fits (W.ordinary d r f A B) U l → Union.Laws (service p a l) U C := by
  obtain ⟨A,B,C,laws⟩ := ordinary_bound p a
  obtain ⟨M,N,bd⟩ := budget p.ordinary l
  refine ⟨A,B,C+M+N+3,?_⟩
  intro W d r f U single colors links fit
  exact fit.laws (colors.ordinary links) (laws W d r f _ _ single colors links) bd

end GMP.Near.Prefix
