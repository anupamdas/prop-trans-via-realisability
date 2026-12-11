import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["Char"] = undefined;
exports["primIsLower"] = x => /\p{Ll}/u.test(x);
exports["primIsDigit"] = x => /\d/u.test(x);
exports["primIsAlpha"] = x => /\p{L}/u.test(x);
exports["primIsSpace"] = x => /\p{space}/u.test(x);
exports["primIsAscii"] = x => x.codePointAt(0) < 128;
exports["primIsLatin1"] = x => x.codePointAt(0) < 256;
exports["primIsPrint"] = x => !/[\p{Cc}\p{Cf}]/u.test(x);
exports["primIsHexDigit"] = x => /\p{AHex}/u.test(x);
exports["primToUpper"] = x => x.toUpperCase();
exports["primToLower"] = x => x.toLowerCase();
exports["primCharToNat"] = x => BigInt(x.codePointAt(0));
exports["primNatToChar"] = function(x) { const y = x % 0x110000n; return 0xD800n <= y && y <= 0xDFFFn ? '�' : String.fromCodePoint(Number(y)); };
exports["primCharEquality"] = x => y => x === y;

;export default exports;
