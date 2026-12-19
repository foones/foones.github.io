/* The text screen: a grid of 8x16 characters drawn with the bitmap font
 * on a canvas, as the original SDL version does. */

var MAP_WIDTH_TILES = 100;
var MAP_HEIGHT_TILES = 30;
var INFO_WIDTH_TILES = 33;
var SCREEN_WIDTH_TILES = MAP_WIDTH_TILES + INFO_WIDTH_TILES;
var SCREEN_HEIGHT_TILES = MAP_HEIGHT_TILES;
var SCREEN_WIDTH = CHAR_WIDTH * SCREEN_WIDTH_TILES;
var SCREEN_HEIGHT = CHAR_HEIGHT * SCREEN_HEIGHT_TILES + 2;

var COL_BLACK = [0, 0, 0];
var COL_GRAY = [128, 128, 128];
var COL_WHITE = [255, 255, 255];
var COL_LIGHTGREEN = [0, 255, 0];
var COL_RED = [255, 0, 0];
var COL_BLUE = [0, 0, 128];
var COL_GREEN = [0, 128, 0];
var COL_YELLOW = [255, 255, 0];
var COL_CYAN = [0, 255, 255];
var COL_DARKBLUE = [0, 0, 96];
/* Terrain colors */
var COLT_BLUE = [64, 64, 128];
var COLT_YELLOW = [128, 128, 64];
var COLT_BROWN = [64, 64, 0];
var COLT_GREEN = [0, 128, 0];
var COLT_LIGHTGREEN = [64, 128, 64];
var COLT_LIGHTCYAN = [64, 128, 128];
var COLT_LIGHTGRAY = [128, 128, 128];
var COL_ROAD = [175, 115, 50];
var COL_RAIL = [210, 210, 210];
var COL_TITLE_BG = [0, 0, 128];
var COL_HEADING = [255, 255, 0];
var COL_DIM = [140, 140, 140];
var COL_FOOD = [0, 220, 0];
var COL_SHIELDS = [220, 160, 40];
var COL_TRADE = [0, 200, 255];

var Screen = {
  canvas: null, ctx: null, image: null, buf: null,

  init: function (canvas) {
    canvas.width = SCREEN_WIDTH;
    canvas.height = SCREEN_HEIGHT;
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d');
    this.image = this.ctx.createImageData(SCREEN_WIDTH, SCREEN_HEIGHT);
    this.buf = new Uint32Array(this.image.data.buffer);
  },

  pack: function (c) {
    return (0xff000000 | (c[2] << 16) | (c[1] << 8) | c[0]) >>> 0;
  },

  clear: function () { this.buf.fill(this.pack(COL_BLACK)); },

  flip: function () { this.ctx.putImageData(this.image, 0, 0); },

  rect: function (x, y, w, h, color) {
    var v = this.pack(color), buf = this.buf;
    var x1 = Math.min(x + w, SCREEN_WIDTH), y1 = Math.min(y + h, SCREEN_HEIGHT);
    x = Math.max(x, 0);
    y = Math.max(y, 0);
    for (var yy = y; yy < y1; yy++) {
      var row = yy * SCREEN_WIDTH;
      for (var xx = x; xx < x1; xx++) buf[row + xx] = v;
    }
  },

  rectCoords: function (x0, y0, x1, y1, color) {
    this.rect(x0, y0, x1 + 1 - x0, y1 + 1 - y0, color);
  },

  pixel: function (x, y, color) {
    if (x >= 0 && y >= 0 && x < SCREEN_WIDTH && y < SCREEN_HEIGHT)
      this.buf[y * SCREEN_WIDTH + x] = this.pack(color);
  },

  /* A character at text cell (i, j); null colors are transparent */
  putChar: function (i, j, chr, fg, bg) {
    if (i < 0 || j < 0 || i >= SCREEN_WIDTH_TILES || j > SCREEN_HEIGHT_TILES)
      return;
    var x0 = i * CHAR_WIDTH, y0 = j * CHAR_HEIGHT, buf = this.buf;
    var f = fg ? this.pack(fg) : 0, b = bg ? this.pack(bg) : 0;
    var glyph = CHAR_TABLE[chr & 0xff];
    for (var dy = 0; dy < CHAR_HEIGHT; dy++) {
      var y = y0 + dy;
      if (y >= SCREEN_HEIGHT) break;
      var bits = glyph[dy], row = y * SCREEN_WIDTH + x0;
      for (var dx = 0; dx < CHAR_WIDTH; dx++) {
        if (bits & 1) { if (fg) buf[row + dx] = f; }
        else if (bg) buf[row + dx] = b;
        bits >>= 1;
      }
    }
  },

  putText: function (i, j, s, fg, bg) {
    for (var k = 0; k < s.length; k++)
      this.putChar(i + k, j, s.charCodeAt(k), fg, bg);
  },

  /* Text between backquotes is highlighted; '|' is drawn in llcolor */
  putHighlighted: function (i, j, s, fg, ll, hl, bg) {
    var highlight = false, ii = i;
    for (var k = 0; k < s.length; k++) {
      var c = s.charCodeAt(k);
      if (c === 96) { highlight = !highlight; continue; }
      this.putChar(ii++, j, c, c === 124 ? ll : highlight ? hl : fg, bg);
    }
  }
};

/*** Text helpers ***/

function padRight(s, n) {
  s = String(s);
  while (s.length < n) s += ' ';
  return s;
}

function padLeft(s, n) {
  s = String(s);
  while (s.length < n) s = ' ' + s;
  return s;
}

function signed(n) { return (n >= 0 ? '+' : '') + n; }

function truncate(s, n) { return String(s).slice(0, Math.max(n, 0)); }

function repeat(s, n) { return n > 0 ? new Array(n + 1).join(s) : ''; }

/* Splits a text into lines of at most `width` characters */
function wrapText(text, width) {
  var lines = [], line = '';
  text.split(/\s+/).forEach(function (word) {
    if (!word) return;
    if (line && line.length + 1 + word.length > width) {
      lines.push(line);
      line = '';
    }
    line += (line ? ' ' : '') + word;
  });
  if (line || lines.length === 0) lines.push(line);
  return lines;
}

/* Joins words into lines of at most `width` characters */
function wrapWords(words, sep, width) {
  var lines = [], line = '';
  words.forEach(function (w) {
    var extra = line ? sep.length : 0;
    if (line && line.length + extra + w.length > width) {
      lines.push(line);
      line = '';
    }
    line += (line ? sep : '') + w;
  });
  if (line) lines.push(line);
  return lines;
}

function tribeBg(tribeId) { return TRIBE[tribeId].bg; }

function tribeFg(tribeId) {
  var c = TRIBE[tribeId].bg;
  var luma = 299 * c[0] + 587 * c[1] + 114 * c[2];
  return luma > 128 * 1000 ? COL_BLACK : COL_WHITE;
}
