import LongTails.Template

namespace OracleTemplate

abbrev fixedSetup (S : Setup) (p : S.Params) : Setup where
  numOracles := S.numOracles
  Params := Unit
  Public := S.Public
  Instance := S.Instance
  Query := S.Query
  Reply := S.Reply
  Output := S.Output
  publicInput _ := S.publicInput p
  valid _ := S.valid p
  admissible _ := S.admissible p
  successful _ := S.successful p
  allowedAlgorithm := S.allowedAlgorithm

end OracleTemplate
