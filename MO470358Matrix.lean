import OMAStatements.S_mo_470358
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A matrix model for the shifted two-squares correlation

The integer identity behind the fixed-progression argument for
https://mathoverflow.net/questions/470358. The final counting identity applies
to every `n` and counts signs and order on both sides.
-/

namespace OMA.S_mo_470358.MatrixModel

@[ext] structure Entries where
  tl : ℤ
  tr : ℤ
  bl : ℤ
  br : ℤ

def Entries.det (g : Entries) : ℤ := g.tl * g.br - g.tr * g.bl

def Entries.normSq (g : Entries) : ℤ := g.tl ^ 2 + g.tr ^ 2 + g.bl ^ 2 + g.br ^ 2

def Entries.parity (g : Entries) : Prop := g.tl % 2 = g.br % 2 ∧ g.tr % 2 = g.bl % 2

abbrev Rep (n : ℕ) := {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)}

abbrev Matrices (n : ℕ) := {g : Entries //
  g.parity ∧ g.det = 1 ∧ g.normSq = 4 * (n : ℤ) + 2}

def encode (p s : ℤ × ℤ) : Entries := ⟨s.1 + p.1, s.2 + p.2, p.2 - s.2, s.1 - p.1⟩

def lower (g : Entries) : ℤ × ℤ := ((g.tl - g.br) / 2, (g.tr + g.bl) / 2)

def upper (g : Entries) : ℤ × ℤ := ((g.tl + g.br) / 2, (g.tr - g.bl) / 2)

private theorem lower_encode (p s : ℤ × ℤ) : lower (encode p s) = p := by
  rcases p with ⟨x,y⟩
  rcases s with ⟨u,v⟩
  ext <;> simp [lower, encode] <;> omega

private theorem upper_encode (p s : ℤ × ℤ) : upper (encode p s) = s := by
  rcases p with ⟨x,y⟩
  rcases s with ⟨u,v⟩
  ext <;> simp [upper, encode] <;> omega

private theorem encode_decode (g : Entries) (h : g.parity) : encode (lower g) (upper g) = g := by
  rcases g with ⟨A,B,C,D⟩
  change A % 2 = D % 2 ∧ B % 2 = C % 2 at h
  ext <;> simp [lower, upper, encode] <;> omega

private theorem shape (p s : ℤ × ℤ) :
    (encode p s).det = (s.1 ^ 2 + s.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2) ∧
    (encode p s).normSq = 2 * ((s.1 ^ 2 + s.2 ^ 2) + (p.1 ^ 2 + p.2 ^ 2)) := by
  constructor <;> simp [Entries.det, Entries.normSq, encode] <;> ring

def correspondence (n : ℕ) : Rep n × Rep (n+1) ≃ Matrices n where
  toFun ps := by
    refine ⟨encode ps.1.val ps.2.val, ?_⟩
    rcases ps with ⟨⟨p,hp⟩,⟨s,hs⟩⟩
    obtain ⟨hd,hn⟩ := shape p s
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Entries.parity, encode]
      omega
    · rw [hd, hs, hp]
      push_cast
      ring
    · rw [hn, hs, hp]
      push_cast
      ring
  invFun g := by
    have h := shape (lower g.val) (upper g.val)
    rw [encode_decode g.val g.property.1, g.property.2.1, g.property.2.2] at h
    refine ⟨⟨lower g.val, ?_⟩, ⟨upper g.val, ?_⟩⟩ <;> push_cast <;> omega
  left_inv ps := by
    apply Prod.ext
    · apply Subtype.ext
      exact lower_encode _ _
    · apply Subtype.ext
      exact upper_encode _ _
  right_inv g := by
    apply Subtype.ext
    exact encode_decode g.val g.property.1

theorem shifted_term_eq_matrix_count (n : ℕ) :
    representations n * representations (n+1) = Nat.card (Matrices n) := by
  simpa only [representations, Nat.card_prod] using Nat.card_congr (correspondence n)

end OMA.S_mo_470358.MatrixModel
